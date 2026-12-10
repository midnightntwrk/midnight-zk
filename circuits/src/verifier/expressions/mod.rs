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

use std::{
    cell::RefCell,
    collections::{BTreeMap, HashMap},
    hash::{Hash, Hasher},
    mem::discriminant,
};

use ff::{Field, PrimeField};
use midnight_proofs::{
    circuit::Layouter,
    plonk::{Error, Expression},
    poly::PolynomialLabel,
};

use crate::{
    field::ExtInstructions,
    instructions::{ArithInstructions, AssignmentInstructions},
    verifier::{
        VerifierField,
        argument::Evaluation,
        utils::{mul_add, try_reduce},
    },
};

pub(crate) mod lookup;
pub(crate) mod permutation;
pub(crate) mod trash;

/// The `index`-th evaluation of the polynomial labelled `label`.
pub(crate) fn eval_at<'a, F: VerifierField>(
    evals_map: &'a BTreeMap<PolynomialLabel, Vec<Evaluation<F>>>,
    label: &PolynomialLabel,
    index: usize,
) -> Result<&'a F::AssignedExt, Error> {
    evals_map
        .get(label)
        .and_then(|evals| evals.get(index))
        .map(|evaluation| evaluation.eval())
        .ok_or_else(|| Error::Synthesis(format!("missing evaluation {index} for {label}")))
}

/// Function to evaluate expressions in-circuit.
///
/// Every sum (including its negations and scalings) is computed as a single
/// linear combination, whose terms are the leaves and products of the sum.
/// Constants are folded into the coefficients.
pub(crate) fn eval_expression<F: VerifierField>(
    layouter: &mut impl Layouter<F>,
    ext_chip: &F::ExtChip,
    advice: &[F::AssignedExt],   // advice evals
    fixed: &[F::AssignedExt],    // fixed evals
    instance: &[F::AssignedExt], // instance evals
    expr: &Expression<F>,
) -> Result<F::AssignedExt, Error> {
    let exprs = core::slice::from_ref(expr);
    let mut evals = eval_expressions(layouter, ext_chip, advice, fixed, instance, exprs)?;
    Ok(evals.pop().unwrap())
}

/// [`eval_expression`] for every expression of `exprs`, computing every
/// distinct product of theirs once.
pub(crate) fn eval_expressions<'a, F: VerifierField>(
    layouter: &mut impl Layouter<F>,
    ext_chip: &F::ExtChip,
    advice: &'a [F::AssignedExt],
    fixed: &'a [F::AssignedExt],
    instance: &'a [F::AssignedExt],
    exprs: &'a [Expression<F>],
) -> Result<Vec<F::AssignedExt>, Error> {
    let evals = Evals {
        advice,
        fixed,
        instance,
        products: RefCell::new(HashMap::new()),
    };
    (exprs.iter()).map(|expr| eval_with(layouter, ext_chip, &evals, expr)).collect()
}

fn eval_with<'a, F: VerifierField>(
    layouter: &mut impl Layouter<F>,
    ext_chip: &F::ExtChip,
    evals: &Evals<'a, F>,
    expr: &'a Expression<F>,
) -> Result<F::AssignedExt, Error> {
    let mut terms = vec![];
    let mut constant = F::Ext::ZERO;
    add_terms(
        layouter,
        ext_chip,
        evals,
        expr,
        F::Ext::ONE,
        &mut terms,
        &mut constant,
    )?;
    ext_chip.linear_combination(layouter, &terms, constant)
}

/// A product of an expression: its constant factor and the product of the
/// others.
type Product<F> = (
    <F as midnight_curves::ff_ext::WithExtension>::Ext,
    Option<<F as VerifierField>::AssignedExt>,
);

/// The advice, fixed and instance evaluations that expressions refer to.
struct Evals<'a, F: VerifierField> {
    advice: &'a [F::AssignedExt],
    fixed: &'a [F::AssignedExt],
    instance: &'a [F::AssignedExt],
    /// The products and sums computed so far, by their expression.
    products: RefCell<HashMap<Key<'a, F>, Product<F>>>,
}

/// The distinct factors of a product, with their multiplicities.
type Factors<'a, F> = Vec<(Key<'a, F>, <F as VerifierField>::AssignedExt, u32)>;

/// An expression as a key of [`Evals::products`], hashed by its structure.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Key<'a, F: Field>(&'a Expression<F>);

impl<F: PrimeField> Hash for Key<'_, F> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_expression(self.0, 4, state)
    }
}

/// Hashes the structure of `expr` down to `depth` levels below its root, so
/// that equal expressions have equal hashes.
fn hash_expression<F: PrimeField, H: Hasher>(expr: &Expression<F>, depth: usize, state: &mut H) {
    discriminant(expr).hash(state);
    match expr {
        Expression::Constant(k) => k.to_repr().as_ref().hash(state),
        Expression::Selector(s) => s.index().hash(state),
        Expression::Fixed(q) => q.index().hash(state),
        Expression::Advice(q) => q.index.hash(state),
        Expression::Instance(q) => q.index.hash(state),
        _ if depth == 0 => {}
        Expression::Negated(e) => hash_expression(e, depth - 1, state),
        Expression::Sum(a, b) | Expression::Product(a, b) => {
            hash_expression(a, depth - 1, state);
            hash_expression(b, depth - 1, state);
        }
        Expression::Scaled(e, k) => {
            hash_expression(e, depth - 1, state);
            k.to_repr().as_ref().hash(state);
        }
    }
}

/// Adds `coeff * expr` to the linear combination `sum terms + constant`.
#[allow(clippy::too_many_arguments)]
fn add_terms<'a, F: VerifierField>(
    layouter: &mut impl Layouter<F>,
    ext_chip: &F::ExtChip,
    evals: &Evals<'a, F>,
    expr: &'a Expression<F>,
    coeff: F::Ext,
    terms: &mut Vec<(F::Ext, F::AssignedExt)>,
    constant: &mut F::Ext,
) -> Result<(), Error> {
    let mut add = |e, c, terms: &mut _, constant: &mut _| {
        add_terms(layouter, ext_chip, evals, e, c, terms, constant)
    };
    match expr {
        Expression::Selector(_) => panic!("Virtual selector are removed during optimisation"),
        Expression::Constant(k) => *constant += coeff * F::Ext::from(*k),
        Expression::Negated(e) => add(e, -coeff, terms, constant)?,
        Expression::Scaled(e, k) => add(e, coeff * F::Ext::from(*k), terms, constant)?,
        Expression::Sum(e1, e2) => {
            add(e1, coeff, terms, constant)?;
            add(e2, coeff, terms, constant)?;
        }
        Expression::Product(..) => {
            let cached = evals.products.borrow().get(&Key(expr)).cloned();
            let (scale, product) = match cached {
                Some(cached) => cached,
                None => {
                    let mut scale = F::Ext::ONE;
                    let mut factors = vec![];
                    add_factors(layouter, ext_chip, evals, expr, &mut scale, &mut factors)?;
                    let factors = (factors.iter())
                        .map(|(_, x, m)| pow(layouter, ext_chip, x, *m))
                        .collect::<Result<Vec<_>, Error>>()?;
                    let product = match factors.is_empty() {
                        true => None,
                        false => Some(ext_chip.mul_many(layouter, &factors)?),
                    };
                    evals.products.borrow_mut().insert(Key(expr), (scale, product.clone()));
                    (scale, product)
                }
            };
            match product {
                None => *constant += coeff * scale,
                Some(product) => terms.push((coeff * scale, product)),
            }
        }
        Expression::Fixed(q) => terms.push((coeff, evals.fixed[q.index().unwrap()].clone())),
        Expression::Advice(q) => terms.push((coeff, evals.advice[q.index.unwrap()].clone())),
        Expression::Instance(q) => terms.push((coeff, evals.instance[q.index.unwrap()].clone())),
    }
    Ok(())
}

/// Splits the product `expr` into its factors, so that `expr` equals the
/// product of the given `scale`, every constant factor and every non-constant
/// factor. The constant factors (including the constants of `Scaled` and
/// `Negated`, and the sums that evaluate to a constant) are multiplied into
/// `scale`, and the non-constant ones are counted in `factors`. Sums are not
/// expanded: each of them is evaluated (as a linear combination) into a
/// single factor.
fn add_factors<'a, F: VerifierField>(
    layouter: &mut impl Layouter<F>,
    ext_chip: &F::ExtChip,
    evals: &Evals<'a, F>,
    expr: &'a Expression<F>,
    scale: &mut F::Ext,
    factors: &mut Factors<'a, F>,
) -> Result<(), Error> {
    let push = |factors: &mut Factors<'a, F>, x| match factors
        .iter_mut()
        .find(|(k, ..)| *k == Key(expr))
    {
        Some((.., m)) => *m += 1,
        None => factors.push((Key(expr), x, 1)),
    };
    match expr {
        Expression::Constant(k) => *scale *= F::Ext::from(*k),
        Expression::Negated(e) => {
            *scale = -*scale;
            add_factors(layouter, ext_chip, evals, e, scale, factors)?
        }
        Expression::Scaled(e, k) => {
            *scale *= F::Ext::from(*k);
            add_factors(layouter, ext_chip, evals, e, scale, factors)?
        }
        Expression::Product(e1, e2) => {
            add_factors(layouter, ext_chip, evals, e1, scale, factors)?;
            add_factors(layouter, ext_chip, evals, e2, scale, factors)?;
        }
        Expression::Sum(..) | Expression::Selector(_) => {
            let cached = evals.products.borrow().get(&Key(expr)).cloned();
            let (k, sum) = match cached {
                Some(cached) => cached,
                None => {
                    let sum = eval_with(layouter, ext_chip, evals, expr)?;
                    let cached = match ext_chip.as_constant(&sum) {
                        Some(k) => (k, None),
                        None => (F::Ext::ONE, Some(sum)),
                    };
                    evals.products.borrow_mut().insert(Key(expr), cached.clone());
                    cached
                }
            };
            *scale *= k;
            if let Some(sum) = sum {
                push(factors, sum)
            }
        }
        Expression::Fixed(q) => push(factors, evals.fixed[q.index().unwrap()].clone()),
        Expression::Advice(q) => push(factors, evals.advice[q.index.unwrap()].clone()),
        Expression::Instance(q) => push(factors, evals.instance[q.index.unwrap()].clone()),
    }
    Ok(())
}

/// `x^m`, for `m > 0`, by square-and-multiply.
fn pow<F: VerifierField>(
    layouter: &mut impl Layouter<F>,
    ext_chip: &F::ExtChip,
    x: &F::AssignedExt,
    m: u32,
) -> Result<F::AssignedExt, Error> {
    let mut square = x.clone();
    let mut acc = (m & 1 == 1).then(|| x.clone());
    for i in 1..u32::BITS - m.leading_zeros() {
        square = ext_chip.mul(layouter, &square, &square, None)?;
        if m >> i & 1 == 1 {
            acc = Some(match acc {
                Some(acc) => ext_chip.mul(layouter, &acc, &square, None)?,
                None => square.clone(),
            });
        }
    }
    Ok(acc.expect("the exponent is positive"))
}

pub(crate) fn compress_expressions<F: VerifierField>(
    layouter: &mut impl Layouter<F>,
    ext_chip: &F::ExtChip,
    advice_evals: &[F::AssignedExt],
    fixed_evals: &[F::AssignedExt],
    instance_evals: &[F::AssignedExt],
    r: &F::AssignedExt,
    expressions: &[Expression<F>],
) -> Result<F::AssignedExt, Error> {
    let evaluated_expressions = expressions
        .iter()
        .map(|expression| {
            eval_expression::<F>(
                layouter,
                ext_chip,
                advice_evals,
                fixed_evals,
                instance_evals,
                expression,
            )
        })
        .collect::<Result<Vec<_>, Error>>()?;

    try_reduce(evaluated_expressions, |acc, eval| {
        // acc := acc * r + eval
        mul_add(layouter, ext_chip, &acc, r, &eval)
    })
}
