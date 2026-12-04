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

//! A module for in-circuit generic arguments. It is the in-circuit analog of
//! file proofs/src/plonk/argument.rs and its `verifier` submodule.
//!
//! A group of polynomials committed together, identified by their labels, is
//! read from the transcript as a single commitment and opened at the points
//! that [eval_points] assigns to each label. The arguments that own those
//! polynomials recover their evaluations from [Evaluated::evals_map], keyed by
//! label; the corresponding identities live in our `expressions/` directory.

use std::collections::{BTreeMap, BTreeSet};

use ff::Field;
use midnight_curves::ff_ext::{ExtensionField, WithExtension};
use midnight_proofs::{
    circuit::Layouter,
    plonk::{ConstraintSystem, Error},
    poly::{PolynomialLabel, Rotation},
    transcript::Hashable,
};

use crate::{
    CircuitField,
    instructions::ArithInstructions,
    verifier::{
        VerifierField,
        absorbed_vk::AbsorbedVk,
        pcs::{AssignedCommitment, InCircuitPCS, VerifierQuery},
        transcript_gadget::InCircuitTranscript,
    },
};

/// The evaluation of a polynomial at a point, both assigned in-circuit.
#[derive(Clone, Debug)]
pub(crate) struct Evaluation<F: VerifierField> {
    point: F::AssignedExt,
    eval: F::AssignedExt,
}

impl<F: VerifierField> Evaluation<F> {
    /// The claimed evaluation.
    pub(crate) fn eval(&self) -> &F::AssignedExt {
        &self.eval
    }
}

/// Every rotation of `x` at which a polynomial of `cs` is opened: those
/// [eval_points] may use, and those of the instance and fixed queries.
pub(crate) fn rotations<F: CircuitField>(cs: &ConstraintSystem<F>) -> BTreeSet<Rotation> {
    [
        Rotation::cur(),
        Rotation::next(),
        Rotation(-((cs.blinding_factors() + 1) as i32)),
    ]
    .into_iter()
    .chain(cs.advice_queries().iter().map(|&(_, rotation)| rotation))
    .chain(cs.instance_queries().iter().map(|&(_, rotation)| rotation))
    .chain(cs.fixed_queries().iter().map(|&(_, rotation)| rotation))
    .collect()
}

/// The evaluation points at which the polynomial of the given label needs to be
/// evaluated.
///
/// The opening points are argument-specific, but they are all listed here so
/// that a single implementation serves the whole group, with no trait to
/// dispatch on: `PolynomialLabel` is defined outside the arguments and already
/// names their specifics, so the label alone decides.
///
/// It must agree with its off-circuit counterpart in
/// proofs/src/plonk/argument.rs.
fn eval_points<F: VerifierField>(
    cs: &ConstraintSystem<F>,
    label: &PolynomialLabel,
    x_rotations: &BTreeMap<Rotation, F::AssignedExt>,
) -> Vec<F::AssignedExt> {
    let at = |rotation: Rotation| x_rotations[&rotation].clone();
    match label {
        PolynomialLabel::Fixed(i) => cs
            .fixed_queries()
            .iter()
            .filter(|(column, _)| column.index() == *i)
            .map(|&(_, rotation)| at(rotation))
            .collect(),
        PolynomialLabel::Advice(i) => cs
            .advice_queries()
            .iter()
            .filter(|(column, _)| column.index() == *i)
            .map(|&(_, rotation)| at(rotation))
            .collect(),
        PolynomialLabel::PermutationFixed(_) => vec![at(Rotation::cur())],
        PolynomialLabel::PermutationAccumulator(i) => {
            // Every set but the last is also opened at the last usable row, to
            // chain it to the next one.
            if i + 1 < cs.permutation().num_sets(cs.degree()) {
                vec![
                    at(Rotation::cur()),
                    at(Rotation::next()),
                    at(Rotation(-((cs.blinding_factors() + 1) as i32))),
                ]
            } else {
                vec![at(Rotation::cur()), at(Rotation::next())]
            }
        }
        PolynomialLabel::LogupMultiplicities(_) => vec![at(Rotation::cur())],
        PolynomialLabel::LogupHelper(_, _) => vec![at(Rotation::cur())],
        PolynomialLabel::LogupAggregator(_) => vec![at(Rotation::cur()), at(Rotation::next())],
        PolynomialLabel::Trash(_) => vec![at(Rotation::cur())],
        // The verifier derives h_0(x) from nu(x) rather than reading it; see
        // the `insert` of each `Evaluated`.
        PolynomialLabel::QuotientPiece(0) => vec![],
        PolynomialLabel::QuotientPiece(_) => vec![at(Rotation::cur())],
        // The verifier derives the first coordinate of h_0(x) from h_0(x) and
        // the others.
        PolynomialLabel::Coordinate(label, i) => match **label {
            PolynomialLabel::QuotientPiece(0) if *i > 0 => vec![at(Rotation::cur())],
            _ => eval_points(cs, label, x_rotations),
        },
        _ => unreachable!(),
    }
}

/// The labels under which the polynomial `label`, whose coefficients are in
/// the extension, is committed: those of its coordinates, or `label` itself if
/// the extension is the base field.
pub(crate) fn coordinates<F: VerifierField>(label: PolynomialLabel) -> Vec<PolynomialLabel> {
    match F::Ext::DEGREE {
        1 => vec![label],
        d => (0..d)
            .map(|i| PolynomialLabel::Coordinate(Box::new(label.clone()), i))
            .collect(),
    }
}

/// The `i`-th element of the basis of the extension.
pub(crate) fn basis<F: VerifierField>(i: usize) -> F::Ext {
    let mut coords = vec![F::ZERO; F::Ext::DEGREE];
    coords[i] = F::ONE;
    F::Ext::from_coords(&coords)
}

/// The evaluations of every polynomial committed through its coordinates,
/// combined from those of its coordinates.
pub(crate) fn combine_coordinates<F: VerifierField>(
    layouter: &mut impl Layouter<F>,
    ext_chip: &F::ExtChip,
    evals_map: &BTreeMap<PolynomialLabel, Vec<Evaluation<F>>>,
) -> Result<BTreeMap<PolynomialLabel, Vec<Evaluation<F>>>, Error> {
    // Every combined evaluation: its point, and the terms of its linear
    // combination.
    type Terms<F> = Vec<(<F as WithExtension>::Ext, <F as VerifierField>::AssignedExt)>;
    type Combined<F> = Vec<(<F as VerifierField>::AssignedExt, Terms<F>)>;
    let mut combined: BTreeMap<PolynomialLabel, Combined<F>> = BTreeMap::new();
    for (label, evals) in evals_map {
        let (label, e_i) = match label {
            PolynomialLabel::Coordinate(label, i) => ((**label).clone(), basis::<F>(*i)),
            _ => (label.clone(), F::Ext::ONE),
        };
        let acc = (combined.entry(label))
            .or_insert_with(|| evals.iter().map(|e| (e.point.clone(), vec![])).collect());
        for ((_, terms), e) in acc.iter_mut().zip(evals) {
            terms.push((e_i, e.eval.clone()));
        }
    }
    (combined.into_iter())
        .map(|(label, evals)| {
            let evals = (evals.into_iter())
                .map(|(point, terms)| {
                    let eval = match terms.as_slice() {
                        [(c, eval)] if *c == F::Ext::ONE => eval.clone(),
                        _ => ext_chip.linear_combination(layouter, &terms, F::Ext::ZERO)?,
                    };
                    Ok(Evaluation { point, eval })
                })
                .collect::<Result<_, Error>>()?;
            Ok((label, evals))
        })
        .collect()
}

/// A group of polynomials read from the transcript as a single commitment.
#[derive(Clone, Debug)]
pub(crate) struct Committed<F: VerifierField, PCS: InCircuitPCS<F>> {
    commitment: AssignedCommitment<F, PCS>,
    polynomial_labels: Vec<PolynomialLabel>,
}

/// Builds the fixed group of the absorbed verifying key, which binds it to the
/// transcript as reading a commitment from the proof does.
pub(crate) fn committed_from_key<F: VerifierField, PCS: InCircuitPCS<F>>(
    vk: &AbsorbedVk<'_, F, PCS>,
) -> Committed<F, PCS> {
    Committed {
        commitment: vk.phase0_commitment().clone(),
        polynomial_labels: vk.phase0_labels(),
    }
}

/// Reads the commitment to the polynomials of the given labels.
pub(crate) fn read_committed<F, PCS, T>(
    layouter: &mut impl Layouter<F>,
    commitment_chip: &PCS::CommitmentChip,
    labels: &[PolynomialLabel],
    transcript: &mut T,
) -> Result<Committed<F, PCS>, Error>
where
    F: VerifierField,
    PCS: InCircuitPCS<F>,
    PCS::Commitment: Hashable<T::Hash>,
    T: InCircuitTranscript<F>,
{
    Ok(Committed {
        commitment: <PCS as InCircuitPCS<F>>::read_commitment(
            layouter,
            commitment_chip,
            transcript,
            labels,
        )?,
        polynomial_labels: labels.to_vec(),
    })
}

/// A [Committed] group whose polynomials have been opened at their evaluation
/// points.
#[derive(Clone, Debug)]
pub(crate) struct Evaluated<F: VerifierField, PCS: InCircuitPCS<F>> {
    committed: Committed<F, PCS>,
    pub(crate) evals_map: BTreeMap<PolynomialLabel, Vec<Evaluation<F>>>,
}

impl<F: VerifierField, PCS: InCircuitPCS<F>> Committed<F, PCS> {
    /// Reads the evaluation of every polynomial of the group at each of its
    /// evaluation points.
    pub(crate) fn evaluate<T>(
        self,
        layouter: &mut impl Layouter<F>,
        ext_chip: &F::ExtChip,
        cs: &ConstraintSystem<F>,
        x_rotations: &BTreeMap<Rotation, F::AssignedExt>,
        transcript: &mut T,
    ) -> Result<Evaluated<F, PCS>, Error>
    where
        F::Ext: Hashable<T::Hash>,
        T: InCircuitTranscript<F>,
    {
        let mut evals_map: BTreeMap<PolynomialLabel, Vec<Evaluation<F>>> = BTreeMap::new();

        for label in &self.polynomial_labels {
            let eval_points = eval_points::<F>(cs, label, x_rotations);
            let mut evals = Vec::with_capacity(eval_points.len());
            for point in eval_points {
                evals.push(Evaluation {
                    point,
                    eval: transcript.read(layouter, ext_chip, &())?,
                });
            }

            if evals_map.insert(label.clone(), evals).is_some() {
                return Err(Error::DuplicatedLabel);
            }
        }

        Ok(Evaluated {
            committed: self,
            evals_map,
        })
    }
}

// "expressions" are implemented in our `expressions/` directory.

impl<'a, F: VerifierField, PCS: InCircuitPCS<F>> Evaluated<F, PCS> {
    /// Adds the evaluation `eval` at `point` of the group's polynomial `label`,
    /// one derived rather than read from the proof.
    pub(crate) fn insert(
        &mut self,
        label: PolynomialLabel,
        point: F::AssignedExt,
        eval: F::AssignedExt,
    ) {
        self.evals_map.insert(label, vec![Evaluation { point, eval }]);
    }

    /// The queries that the multi-open argument checks for this group.
    pub(crate) fn queries(&'a self) -> Vec<VerifierQuery<'a, F, PCS>> {
        self.evals_map
            .iter()
            .flat_map(|(label, evaluations)| {
                evaluations.iter().map(|evaluation| {
                    VerifierQuery::new(
                        &evaluation.point,
                        &self.committed.commitment,
                        label.clone(),
                        &evaluation.eval,
                    )
                })
            })
            .collect()
    }
}
