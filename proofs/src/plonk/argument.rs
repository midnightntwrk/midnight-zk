use std::collections::{BTreeMap, BTreeSet};

use ff::{Field, PrimeField};
use midnight_curves::ff_ext::{ExtensionField, WithExtension};

use crate::{
    plonk::ConstraintSystem,
    poly::{PolynomialLabel, Rotation},
};

pub(crate) mod prover;
pub(crate) mod verifier;

#[derive(Copy, Clone, Debug)]
pub(crate) struct Evaluation<F> {
    point: F,
    eval: F,
}

impl<F: Copy> Evaluation<F> {
    pub fn eval(&self) -> F {
        self.eval
    }
}

/// Every rotation of `x` at which a polynomial of `cs` is opened: those
/// [`eval_points`] may use, and those of the instance and fixed queries.
pub(crate) fn rotations<F: PrimeField>(cs: &ConstraintSystem<F>) -> BTreeSet<Rotation> {
    [
        Rotation::cur(),
        Rotation::next(),
        Rotation(-((cs.blinding_factors() + 1) as i32)),
    ]
    .into_iter()
    .chain(cs.advice_queries.iter().map(|&(_, rotation)| rotation))
    .chain(cs.instance_queries.iter().map(|&(_, rotation)| rotation))
    .chain(cs.fixed_queries.iter().map(|&(_, rotation)| rotation))
    .collect()
}

/// The evaluation points at which the polynomial of the given label needs to be
/// evaluated, taken from `x_rotations`: `x` rotated by each of [`rotations`].
///
/// The opening points are argument-specific, but they are all listed here so
/// that a single implementation serves the whole group, with no trait to
/// dispatch on: `PolynomialLabel` is defined outside the arguments and already
/// names their specifics, so the label alone decides.
pub(crate) fn eval_points<F: PrimeField, E: Copy>(
    cs: &ConstraintSystem<F>,
    label: &PolynomialLabel,
    x_rotations: &BTreeMap<Rotation, E>,
) -> Vec<E> {
    let at = |rotation: Rotation| x_rotations[&rotation];
    match label {
        PolynomialLabel::Fixed(i) => cs
            .fixed_queries
            .iter()
            .filter(|(column, _)| column.index() == *i)
            .map(|&(_, rotation)| at(rotation))
            .collect(),
        PolynomialLabel::Advice(i) => cs
            .advice_queries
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

/// The labels of the base-field coordinates of the `F::Ext`-valued polynomial
/// `label`: `label` itself if `F::Ext = F`.
pub(crate) fn coordinates<F: WithExtension>(label: PolynomialLabel) -> Vec<PolynomialLabel> {
    match F::Ext::DEGREE {
        1 => vec![label],
        d => (0..d)
            .map(|i| PolynomialLabel::Coordinate(Box::new(label.clone()), i))
            .collect(),
    }
}

/// The `i`-th element of the basis of `F::Ext` over `F`.
pub(crate) fn basis<F: WithExtension>(i: usize) -> F::Ext {
    let mut coords = vec![F::ZERO; F::Ext::DEGREE];
    coords[i] = F::ONE;
    F::Ext::from_coords(&coords)
}

/// The evaluations of `evals_map`, those of coordinates of the same polynomial
/// recombined into those of the polynomial.
pub(crate) fn combine_coordinates<F: WithExtension>(
    evals_map: &BTreeMap<PolynomialLabel, Vec<Evaluation<F::Ext>>>,
) -> BTreeMap<PolynomialLabel, Vec<Evaluation<F::Ext>>> {
    let mut combined: BTreeMap<PolynomialLabel, Vec<Evaluation<F::Ext>>> = BTreeMap::new();
    for (label, evals) in evals_map {
        let (label, e_i) = match label {
            PolynomialLabel::Coordinate(label, i) => ((**label).clone(), basis::<F>(*i)),
            _ => (label.clone(), F::Ext::ONE),
        };
        let zeros = || {
            (evals.iter()).map(|e| Evaluation {
                point: e.point,
                eval: F::Ext::ZERO,
            })
        };
        let acc = combined.entry(label).or_insert_with(|| zeros().collect());
        for (acc, e) in acc.iter_mut().zip(evals) {
            acc.eval += e_i * e.eval;
        }
    }
    combined
}
