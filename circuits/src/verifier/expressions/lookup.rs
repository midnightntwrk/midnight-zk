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

//! In-circuit lookup argument constraint expressions.
//!
//! This is the in-circuit analog of `ChunkedArgument::expressions` from
//! `proofs/src/plonk/logup.rs`.

use std::collections::BTreeMap;

use ff::Field;
use midnight_proofs::{
    circuit::Layouter,
    plonk::{Error, Expression},
    poly::PolynomialLabel,
};

use crate::{
    instructions::{ArithInstructions, AssignmentInstructions},
    verifier::{
        VerifierField,
        argument::Evaluation,
        expressions::{compress_expressions, eval_at, eval_expression},
    },
};

#[allow(clippy::too_many_arguments)]
pub(crate) fn lookup_expressions<F: VerifierField>(
    layouter: &mut impl Layouter<F>,
    ext_chip: &F::ExtChip,
    argument_index: usize,
    phase1_evals_map: &BTreeMap<PolynomialLabel, Vec<Evaluation<F>>>,
    phase2_evals_map: &BTreeMap<PolynomialLabel, Vec<Evaluation<F>>>,
    selector_expression: &Expression<F>,
    per_flat_input_expressions: &[&[Vec<Expression<F>>]],
    table_expressions: &[Expression<F>],
    advice_evals: &[F::AssignedExt],
    fixed_evals: &[F::AssignedExt],
    instance_evals: &[F::AssignedExt],
    l_0: &F::AssignedExt,
    l_last: &F::AssignedExt,
    l_blind: &F::AssignedExt,
    theta: &F::AssignedExt,
    beta: &F::AssignedExt,
) -> Result<Vec<F::AssignedExt>, Error> {
    let multiplicities_eval = eval_at::<F>(
        phase1_evals_map,
        &PolynomialLabel::LogupMultiplicities(argument_index),
        0,
    )?;

    let aggregator_label = PolynomialLabel::LogupAggregator(argument_index);
    let accumulator_eval = eval_at::<F>(phase2_evals_map, &aggregator_label, 0)?;
    let accumulator_next_eval = eval_at::<F>(phase2_evals_map, &aggregator_label, 1)?;

    let active_rows = {
        ext_chip.linear_combination(
            layouter,
            &[
                (-F::Ext::ONE, l_last.clone()),
                (-F::Ext::ONE, l_blind.clone()),
            ],
            F::Ext::ONE,
        )?
    };

    let selector = eval_expression::<F>(
        layouter,
        ext_chip,
        advice_evals,
        fixed_evals,
        instance_evals,
        selector_expression,
    )?;

    let compressed_table = compress_expressions::<F>(
        layouter,
        ext_chip,
        advice_evals,
        fixed_evals,
        instance_evals,
        theta,
        table_expressions,
    )?;
    let compressed_table_with_beta = ext_chip.add(layouter, &compressed_table, beta)?;

    // (l_0(x) + l_last(x)) * Z(x) = 0
    let l_0_plus_l_last = ext_chip.add(layouter, l_0, l_last)?;
    let boundary = ext_chip.mul(layouter, &l_0_plus_l_last, accumulator_eval, None)?;

    let mut result = vec![boundary];
    let mut sum_helpers: Option<F::AssignedExt> = None;

    for (j, input_expressions) in per_flat_input_expressions.iter().enumerate() {
        let h_eval = eval_at::<F>(
            phase2_evals_map,
            &PolynomialLabel::LogupHelper(argument_index, j),
            0,
        )?;

        let compressed_inputs_with_beta = input_expressions
            .iter()
            .map(|input| {
                let compressed = compress_expressions::<F>(
                    layouter,
                    ext_chip,
                    advice_evals,
                    fixed_evals,
                    instance_evals,
                    theta,
                    input,
                )?;
                ext_chip.add(layouter, &compressed, beta)
            })
            .collect::<Result<Vec<_>, _>>()?;

        let partial_products: Vec<F::AssignedExt> = (0..compressed_inputs_with_beta.len())
            .map(|i| {
                let mut acc = ext_chip.assign_fixed(layouter, F::Ext::ONE)?;
                for (j, input) in compressed_inputs_with_beta.iter().enumerate() {
                    if j != i {
                        acc = ext_chip.mul(layouter, &acc, input, None)?;
                    }
                }
                Ok::<_, Error>(acc)
            })
            .collect::<Result<Vec<_>, _>>()?;

        // Helper constraint: h(x) · ∏ⱼ(fⱼ(x) + β) = Σⱼ ∏_{k≠j}(fₖ(x) + β)
        // This is enforced at every row so that the constraint degree stays low —
        // multiplying by the selector would raise it.
        let product: F::AssignedExt = {
            let mut iter = compressed_inputs_with_beta.into_iter();
            let first = iter.next().expect("compressed_inputs_with_beta should not be empty");
            iter.try_fold(first, |acc, input| {
                ext_chip.mul(layouter, &acc, &input, None)
            })?
        };
        let sum_pp: F::AssignedExt = {
            let mut iter = partial_products.into_iter();
            let first = iter.next().expect("partial_products should not be empty");
            iter.try_fold(first, |acc, input| ext_chip.add(layouter, &acc, &input))?
        };

        // h(x) · ∏ⱼ(fⱼ(x) + β) - Σⱼ ∏_{k≠j}(fₖ(x) + β) = 0
        let helper_constraint = {
            ext_chip.add_and_mul(
                layouter,
                (F::Ext::ZERO, h_eval),
                (F::Ext::ZERO, &product),
                (-F::Ext::ONE, &sum_pp),
                F::Ext::ZERO,
                F::Ext::ONE,
            )?
        };
        result.push(helper_constraint);

        let selector_h = ext_chip.mul(layouter, &selector, h_eval, None)?;
        sum_helpers = Some(match sum_helpers {
            None => selector_h,
            Some(acc) => ext_chip.add(layouter, &acc, &selector_h)?,
        });
    }

    let sum_helpers = sum_helpers.expect("at least one flattened arg");

    // Accumulator constraint:
    // (Z(ωx) - Z(x) - selector·h(x)) · (t(x) + β) + m(x) = 0
    // The selector gates only the input side (h); m is always added
    // so the table-side balance is maintained (see module-level docs in
    // logup.rs).
    let acc_constraint = {
        let z_next_minus_z = ext_chip.sub(layouter, accumulator_next_eval, accumulator_eval)?;
        let aux = ext_chip.sub(layouter, &z_next_minus_z, &sum_helpers)?;
        let acc_step = ext_chip.mul(layouter, &aux, &compressed_table_with_beta, None)?;
        let balance = ext_chip.add(layouter, &acc_step, multiplicities_eval)?;
        ext_chip.mul(layouter, &balance, &active_rows, None)?
    };
    result.push(acc_constraint);

    Ok(result)
}
