// This file is part of MIDNIGHT-ZK.
// Copyright (C) Midnight Foundation
// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// You may not use this file except in compliance with the License.
// You may obtain a copy of the License at
// http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! A module for the in-circuit permutation argument identities (expressions).
//! This is the in-circuit analog of the expressions from file
//! proofs/src/plonk/permutation.rs.
//!
//! The permutation polynomials are opened as the phase-0 group and the
//! accumulators as part of the phase-2 group, so both sets of evaluations are
//! looked up by label.

use std::collections::BTreeMap;

use ff::Field;
use midnight_proofs::{
    circuit::Layouter,
    plonk::{Any, Column, ColumnType, ConstraintSystem, Error},
    poly::{PolynomialLabel, Rotation},
};

use crate::{
    instructions::ArithInstructions,
    verifier::{VerifierField, argument::Evaluation, expressions::eval_at},
};

#[allow(clippy::too_many_arguments)]
pub(crate) fn permutation_expressions<F: VerifierField>(
    layouter: &mut impl Layouter<F>,
    ext_chip: &F::ExtChip,
    cs: &ConstraintSystem<F>,
    phase0_evals_map: &BTreeMap<PolynomialLabel, Vec<Evaluation<F>>>,
    phase2_evals_map: &BTreeMap<PolynomialLabel, Vec<Evaluation<F>>>,
    advice_evals: &[F::AssignedExt],
    fixed_evals: &[F::AssignedExt],
    instance_evals: &[F::AssignedExt],
    l_0: &F::AssignedExt,
    l_last: &F::AssignedExt,
    l_blind: &F::AssignedExt,
    beta: &F::AssignedExt,
    gamma: &F::AssignedExt,
    x: &F::AssignedExt,
) -> Result<Vec<F::AssignedExt>, Error> {
    let chunk_len = cs.degree() - 2;
    let num_sets = cs.permutation().num_sets(cs.degree());

    if num_sets == 0 {
        return Ok(vec![]);
    }

    // Per set: z_i(x), z_i(omega x) and, for every set but the last,
    // z_i(omega^last x). See `eval_points` in verifier/argument.rs.
    let z = |i: usize| -> Result<&F::AssignedExt, Error> {
        eval_at::<F>(
            phase2_evals_map,
            &PolynomialLabel::PermutationAccumulator(i),
            0,
        )
    };
    let z_next = |i: usize| -> Result<&F::AssignedExt, Error> {
        eval_at::<F>(
            phase2_evals_map,
            &PolynomialLabel::PermutationAccumulator(i),
            1,
        )
    };
    let z_last = |i: usize| -> Result<&F::AssignedExt, Error> {
        eval_at::<F>(
            phase2_evals_map,
            &PolynomialLabel::PermutationAccumulator(i),
            2,
        )
    };

    let permutation_evals = (0..cs.permutation().columns.len())
        .map(|i| eval_at::<F>(phase0_evals_map, &PolynomialLabel::PermutationFixed(i), 0).cloned())
        .collect::<Result<Vec<_>, Error>>()?;

    // Enforce only for the first set.
    // l_0(X) * (1 - z_0(X)) = 0
    let id_1 = {
        let z_0 = z(0)?;

        // l_0 * (1 - z_0) computed as l_0 - l_0 * z_0
        ext_chip.add_and_mul(
            layouter,
            (F::Ext::ONE, l_0),
            (F::Ext::ZERO, z_0),
            (F::Ext::ZERO, l_0),
            F::Ext::ZERO,
            -F::Ext::ONE,
        )?
    };

    // Enforce only for the last set.
    // l_last(X) * (z_l(X)^2 - z_l(X)) = 0
    let id_2 = {
        let z_l = z(num_sets - 1)?;

        // z_l**2 - z_l
        let aux = ext_chip.add_and_mul(
            layouter,
            (-F::Ext::ONE, z_l),
            (F::Ext::ZERO, z_l),
            (F::Ext::ZERO, z_l),
            F::Ext::ZERO,
            F::Ext::ONE,
        )?;
        ext_chip.mul(layouter, l_last, &aux, None)?
    };

    // Except for the first set, enforce.
    // l_0(X) * (z_i(X) - z_{i-1}(\omega^(last) X)) = 0
    let ids_3 = (1..num_sets)
        .map(|i| {
            let z_i = z(i)?;
            let z_i_prev = z_last(i - 1)?;

            // l_0 * (z_i - z_i_prev)
            ext_chip.add_and_double_mul(
                layouter,
                (F::Ext::ZERO, l_0),
                (F::Ext::ZERO, z_i),
                (F::Ext::ZERO, z_i_prev),
                F::Ext::ZERO,
                (F::Ext::ONE, -F::Ext::ONE),
            )
        })
        .collect::<Result<Vec<F::AssignedExt>, Error>>()?;

    // And for all the sets we enforce:
    // (1 - (l_last(X) + l_blind(X))) * (
    //   z_i(\omega X) \prod (p(X) + \beta s_i(X) + \gamma)
    // - z_i(X) \prod (p(X) + \delta^i \beta X + \gamma)
    // )
    let ids_4 = cs
        .permutation()
        .get_columns()
        .chunks(chunk_len)
        .zip(permutation_evals.chunks(chunk_len))
        .enumerate()
        .map(move |(chunk_index, (columns, permutation_evals))| {
            let mut left = z_next(chunk_index)?.clone();
            for (eval, permutation_eval) in columns
                .iter()
                .map(|&column| match column.column_type() {
                    Any::Advice => {
                        advice_evals[get_query_index(column, cs.advice_queries())].clone()
                    }
                    Any::Fixed => fixed_evals[get_query_index(column, cs.fixed_queries())].clone(),
                    Any::Instance => {
                        instance_evals[get_query_index(column, cs.instance_queries())].clone()
                    }
                })
                .zip(permutation_evals.iter())
            {
                // left *= &(eval + &(*beta * permutation_eval) + &*gamma);
                let aux = ext_chip.mul(layouter, beta, permutation_eval, None)?;
                let aux = ext_chip.linear_combination(
                    layouter,
                    &[
                        (F::Ext::ONE, aux),
                        (F::Ext::ONE, gamma.clone()),
                        (F::Ext::ONE, eval),
                    ],
                    F::Ext::ZERO,
                )?;

                left = ext_chip.mul(layouter, &left, &aux, None)?;
            }

            let mut right = z(chunk_index)?.clone();

            let mut current_delta = {
                let delta_power =
                    F::Ext::from(F::DELTA.pow_vartime([(chunk_index * chunk_len) as u64]));
                ext_chip.mul(layouter, beta, x, Some(delta_power))?
            };

            for eval in columns.iter().map(|&column| match column.column_type() {
                Any::Advice => advice_evals[get_query_index(column, cs.advice_queries())].clone(),
                Any::Fixed => fixed_evals[get_query_index(column, cs.fixed_queries())].clone(),
                Any::Instance => {
                    instance_evals[get_query_index(column, cs.instance_queries())].clone()
                }
            }) {
                // right *= &(eval + &current_delta + &*gamma);
                let aux = ext_chip.linear_combination(
                    layouter,
                    &[
                        (F::Ext::ONE, eval),
                        (F::Ext::ONE, current_delta.clone()),
                        (F::Ext::ONE, gamma.clone()),
                    ],
                    F::Ext::ZERO,
                )?;
                right = ext_chip.mul(layouter, &right, &aux, None)?;
                current_delta = ext_chip.mul_by_constant(
                    layouter,
                    &current_delta.clone(),
                    F::Ext::from(F::DELTA),
                )?;
            }

            // (left - &right) * (F::Ext::ONE - &(l_last + &l_blind))
            let aux1 = ext_chip.sub(layouter, &left, &right)?;
            let aux2 = ext_chip.linear_combination(
                layouter,
                &[
                    (-F::Ext::ONE, l_last.clone()),
                    (-F::Ext::ONE, l_blind.clone()),
                ],
                F::Ext::ONE,
            )?;
            ext_chip.mul(layouter, &aux1, &aux2, None)
        })
        .collect::<Result<Vec<F::AssignedExt>, Error>>()?;

    Ok([vec![id_1, id_2], ids_3, ids_4].concat())
}

fn get_query_index<C>(column: Column<Any>, queries: &[(Column<C>, Rotation)]) -> usize
where
    C: ColumnType,
    Column<C>: TryFrom<Column<Any>>,
    <Column<C> as TryFrom<Column<Any>>>::Error: std::fmt::Debug,
{
    for (index, query) in queries.iter().enumerate() {
        if query == &(Column::<C>::try_from(column).unwrap(), Rotation::cur()) {
            return index;
        }
    }
    panic!("Query index not found");
}
