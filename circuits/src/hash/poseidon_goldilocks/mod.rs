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

//! A chip for the [Poseidon permutation over
//! Goldilocks](midnight_curves::goldilocks::poseidon).
//!
//! In-circuit, a permutation takes two rows of [`NB_POSEIDON_COLS`] advice
//! columns, constrained by a single gate of degree 8. The input is on the
//! first [`WIDTH`] columns of the first row, and the output on the first
//! [`WIDTH`] columns of the second row. The other cells hold the states after
//! the full rounds but the last one, the S-box inputs of the partial rounds
//! but the first one, and the state after the partial rounds. Every other
//! value is an affine form in the cells and in the S-box outputs `u^7`, of
//! degree 7.
//!
//! The columns of the chip also hold the rows of other gates: a row swapping
//! the children of a Merkle node, before the permutation that compresses them,
//! rows of inner products between elements of the extension and of the native
//! field, products in the extension, and Horner evaluations of polynomials over
//! the extension at native points.

mod sponge;

use std::ops::{Add, Mul};

use ff::Field;
pub use midnight_curves::goldilocks::poseidon::{WIDTH, permutation};
use midnight_curves::{
    ff_ext::ExtensionField,
    goldilocks::{
        Goldilocks as F, GoldilocksExt2 as E,
        poseidon::{HALF_FULL_ROUNDS, PARTIAL_ROUNDS, mds, round_constants},
    },
};
use midnight_proofs::{
    circuit::{Layouter, Region, Value},
    plonk::{Advice, Column, ConstraintSystem, Constraints, Error, Expression, Selector},
    poly::Rotation,
};
pub use sponge::{AssignedDigest, PoseidonGoldilocksSponge, RATE};

use crate::{
    field::{AssignedExt, AssignedNative},
    types::{AssignedBit, InnerValue},
};

/// The number of terms of an inner product per row.
const INNER_PRODUCT_TERMS: usize = 3;

/// The coordinate `i` of `x`.
fn coord(x: E, i: usize) -> F {
    ExtensionField::<F>::coord(&x, i)
}

/// The number of coefficients of a Horner evaluation per row.
const HORNER_TERMS: usize = 4;

/// The number of cells of a permutation, its input and output included.
const NB_CELLS: usize = WIDTH * (2 * HALF_FULL_ROUNDS + 2) + PARTIAL_ROUNDS - 1;

/// The number of advice columns of the chip.
pub const NB_POSEIDON_COLS: usize = WIDTH + (NB_CELLS - 2 * WIDTH).div_ceil(2);

/// The row and column of the `i`-th cell of a permutation. The cells other
/// than the input and output fill the first row, then the second one.
fn position(i: usize) -> (usize, usize) {
    let len = NB_POSEIDON_COLS - WIDTH;
    match i {
        i if i < WIDTH => (0, i),
        i if i >= NB_CELLS - WIDTH => (1, i + WIDTH - NB_CELLS),
        i => ((i - WIDTH) / len, WIDTH + (i - WIDTH) % len),
    }
}

/// A field element or an expression over field elements.
trait Elem: Clone + Add<Output = Self> + Mul<Output = Self> + Mul<F, Output = Self> {
    fn constant(c: F) -> Self;
}

impl Elem for F {
    fn constant(c: F) -> Self {
        c
    }
}

impl Elem for Expression<F> {
    fn constant(c: F) -> Self {
        Expression::Constant(c)
    }
}

fn pow7<T: Elem>(x: T) -> T {
    let x2 = x.clone() * x.clone();
    let x4 = x2.clone() * x2.clone();
    x4 * x2 * x
}

fn linear<T: Elem>(terms: &[(F, &T)]) -> T {
    let terms = terms.iter().filter(|(c, _)| *c != F::ZERO);
    terms.map(|(c, x)| (*x).clone() * *c).reduce(Add::add).unwrap()
}

fn mds_layer<T: Clone>(state: &[T], linear: impl Fn(&[(F, &T)]) -> T) -> Vec<T> {
    let row = |r| linear(&(0..WIDTH).map(|i| (mds(r, i), &state[i])).collect::<Vec<_>>());
    (0..WIDTH).map(row).collect()
}

/// An affine form in the step input `s_0, ..., s_11` and the S-box outputs
/// `p_0, p_1, ...` of the partial rounds.
#[derive(Clone, Debug)]
struct Form {
    coeffs: Vec<F>,
    constant: F,
}

impl Form {
    fn var(i: usize, len: usize) -> Self {
        let mut coeffs = vec![F::ZERO; len];
        coeffs[i] = F::ONE;
        Form {
            coeffs,
            constant: F::ZERO,
        }
    }

    fn linear(terms: &[(F, &Form)]) -> Form {
        let len = terms[0].1.coeffs.len();
        let coeffs = (0..len).map(|j| terms.iter().map(|(c, f)| *c * f.coeffs[j]).sum());
        Form {
            coeffs: coeffs.collect(),
            constant: terms.iter().map(|(c, f)| *c * f.constant).sum(),
        }
    }

    /// The form at `vars`, which may omit trailing variables of coefficient 0.
    fn eval<T: Elem>(&self, vars: &[T]) -> T {
        let terms: Vec<_> = self.coeffs.iter().copied().zip(vars).collect();
        T::constant(self.constant) + linear(&terms)
    }
}

/// The S-box inputs and the output of the partial rounds, as forms in their
/// input and S-box outputs.
fn partial_forms() -> (Vec<Form>, Vec<Form>) {
    let len = WIDTH + PARTIAL_ROUNDS;
    let mut state: Vec<_> = (0..WIDTH).map(|i| Form::var(i, len)).collect();
    let mut inputs = vec![];
    for j in 0..PARTIAL_ROUNDS {
        let rc = round_constants(HALF_FULL_ROUNDS + j);
        state.iter_mut().zip(rc).for_each(|(f, c)| f.constant += c);
        inputs.push(state[0].clone());
        state[0] = Form::var(WIDTH + j, len);
        state = mds_layer(&state, Form::linear);
    }
    (inputs, state)
}

/// The full round `round` of `state`, passing every output to `cell`.
fn full_round<T: Elem>(state: Vec<T>, round: usize, cell: &mut impl FnMut(T) -> T) -> Vec<T> {
    let rc = round_constants(round);
    let sboxed: Vec<_> = state.into_iter().zip(rc).map(|(x, c)| pow7(x + T::constant(c))).collect();
    mds_layer(&sboxed, linear).into_iter().map(cell).collect()
}

/// Runs the permutation on `input`, passing every value with a cell, in order,
/// to `cell`, which returns the value to go on with.
fn run<T: Elem>(input: &[T], mut cell: impl FnMut(T) -> T) {
    let mut state = input.to_vec();
    for round in 0..HALF_FULL_ROUNDS {
        state = full_round(state, round, &mut cell);
    }
    let (inputs, outputs) = partial_forms();
    for (j, form) in inputs.iter().enumerate() {
        let u = form.eval(&state);
        state.push(pow7(if j == 0 { u } else { cell(u) }));
    }
    state = outputs.iter().map(|form| cell(form.eval(&state))).collect();
    for round in HALF_FULL_ROUNDS + PARTIAL_ROUNDS..2 * HALF_FULL_ROUNDS + PARTIAL_ROUNDS {
        state = full_round(state, round, &mut cell);
    }
}

/// The columns and selector of the [Poseidon chip](self).
#[derive(Clone, Debug)]
pub struct PoseidonGoldilocksConfig {
    advice: [Column<Advice>; NB_POSEIDON_COLS],
    selector: Selector,
    swap: Selector,
    inner_product: Selector,
    mul: Selector,
    horner: Selector,
}

/// The [Poseidon chip](self).
#[derive(Clone, Debug)]
pub struct PoseidonGoldilocksChip {
    config: PoseidonGoldilocksConfig,
}

impl PoseidonGoldilocksChip {
    /// The chip of `config`.
    pub fn new(config: PoseidonGoldilocksConfig) -> Self {
        PoseidonGoldilocksChip { config }
    }

    /// Configures the chip on `advice`, enabling equality constraints on its
    /// first [`WIDTH`] columns. The permutations are laid out in parallel to
    /// the regions of other chips if no other chip uses `advice`.
    pub fn configure(
        meta: &mut ConstraintSystem<F>,
        advice: [Column<Advice>; NB_POSEIDON_COLS],
    ) -> PoseidonGoldilocksConfig {
        advice[..WIDTH].iter().for_each(|c| meta.enable_equality(*c));
        let selector = meta.selector();
        meta.create_gate("Poseidon permutation", |meta| {
            let cells: Vec<_> = (0..NB_CELLS)
                .map(|i| {
                    let (row, col) = position(i);
                    meta.query_advice(advice[col], Rotation(row as i32))
                })
                .collect();
            let mut ids = vec![];
            let mut next = cells[WIDTH..].iter();
            run(&cells[..WIDTH], |expr| {
                let cell = next.next().unwrap().clone();
                ids.push(cell.clone() - expr);
                cell
            });
            Constraints::with_selector(selector, ids)
        });

        // A node, its sibling and a bit, then the input of their compression.
        let swap = meta.selector();
        meta.create_gate("Merkle swap", |meta| {
            let [cur, next] = [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let (node, sibling, bit) = (&cur[..4], &cur[4..8], cur[8].clone());
            let mut ids = vec![bit.clone() * (bit.clone() - Expression::Constant(F::ONE))];
            for i in 0..4 {
                let left = node[i].clone() + bit.clone() * (sibling[i].clone() - node[i].clone());
                ids.push(next[i].clone() - left.clone());
                ids.push(next[4 + i].clone() - (node[i].clone() + sibling[i].clone() - left));
                ids.push(next[8 + i].clone());
            }
            Constraints::with_selector(swap, ids)
        });

        // An accumulator `acc`, then terms `(e_j, f_j)`, then `acc + Σ e_j f_j` on
        // the next row, coordinate by coordinate.
        let inner_product = meta.selector();
        meta.create_gate("inner product", |meta| {
            let [cur, next] = [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let ids = (0..2).map(|i| {
                let terms = (0..INNER_PRODUCT_TERMS)
                    .map(|j| cur[2 + 3 * j + i].clone() * cur[4 + 3 * j].clone());
                next[i].clone() - terms.fold(cur[i].clone(), |acc, t| acc + t)
            });
            Constraints::with_selector(inner_product, ids.collect::<Vec<_>>())
        });
        // `a`, `b` and `a b` in the extension `F[X] / (X^2 - w)`.
        let x: E = ExtensionField::<F>::from_coords(&[F::ZERO, F::ONE]);
        let w = coord(x.square(), 0);
        let mul = meta.selector();
        meta.create_gate("extension product", |meta| {
            let [a0, a1, b0, b1, c0, c1] =
                [0, 1, 2, 3, 4, 5].map(|i| meta.query_advice(advice[i], Rotation::cur()));
            let ids = [
                c0 - (a0.clone() * b0.clone() + a1.clone() * b1.clone() * w),
                c1 - (a0 * b1 + a1 * b0),
            ];
            Constraints::with_selector(mul, ids.to_vec())
        });

        // A point `x`, an accumulator `acc` and coefficients `c_1, c_2, ...`,
        // then `(((acc x + c_1) x + c_2) x + ...)` on the next row.
        let horner = meta.selector();
        meta.create_gate("Horner", |meta| {
            let [cur, next] = [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let ids = (0..2).map(|i| {
                let acc = (0..HORNER_TERMS).fold(cur[1 + i].clone(), |acc, j| {
                    acc * cur[0].clone() + cur[3 + 2 * j + i].clone()
                });
                next[1 + i].clone() - acc
            });
            Constraints::with_selector(horner, ids.collect::<Vec<_>>())
        });
        PoseidonGoldilocksConfig {
            advice,
            selector,
            swap,
            inner_product,
            mul,
            horner,
        }
    }

    /// Assigns the permutation of `input` from row `offset` of `region`, whose
    /// input cells must be assigned and constrained by the caller.
    fn assign_permutation(
        &self,
        region: &mut Region<'_, F>,
        offset: usize,
        input: Value<Vec<F>>,
    ) -> Result<[AssignedNative<F>; WIDTH], Error> {
        let config = &self.config;
        config.selector.enable(region, offset)?;
        let values = input.map(|input| {
            let mut cells = input.clone();
            run(&input, |x| {
                cells.push(x);
                x
            });
            cells
        });
        let mut output = vec![];
        for i in WIDTH..NB_CELLS {
            let (row, col) = position(i);
            let value = values.as_ref().map(|v| v[i]);
            let cell =
                region.assign_advice(|| "cell", config.advice[col], offset + row, || value)?;
            if i >= NB_CELLS - WIDTH {
                output.push(AssignedNative::from_cell(cell));
            }
        }
        Ok(output.try_into().unwrap())
    }

    /// The first 4 elements of the permutation of the children of a Merkle
    /// node followed by zeros, where the children are `node` and `sibling`,
    /// swapped if `bit` is set, in a region of 3 rows.
    pub fn hash_swapped(
        &self,
        layouter: &mut impl Layouter<F>,
        node: &[AssignedNative<F>; 4],
        sibling: &[AssignedNative<F>; 4],
        bit: &AssignedBit<F>,
    ) -> Result<[AssignedNative<F>; 4], Error> {
        let config = &self.config;
        let bit: AssignedNative<F> = bit.clone().into();
        layouter.assign_region(
            || "Merkle node",
            |mut region| {
                config.swap.enable(&mut region, 0)?;
                for (i, cell) in node.iter().chain(sibling).chain([&bit]).enumerate() {
                    cell.copy_advice(|| "node", &mut region, config.advice[i], 0)?;
                }
                let value = |cells: &[AssignedNative<F>]| {
                    Value::<Vec<F>>::from_iter(cells.iter().map(|c| c.value().copied()))
                };
                let input = value(node).zip(value(sibling)).zip(bit.value()).map(|((n, s), b)| {
                    let (l, r) = if *b == F::ONE { (s, n) } else { (n, s) };
                    [l, r, vec![F::ZERO; WIDTH - 8]].concat()
                });
                for i in 0..WIDTH {
                    let v = input.as_ref().map(|v| v[i]);
                    region.assign_advice(|| "input", config.advice[i], 1, || v)?;
                }
                let output = self.assign_permutation(&mut region, 1, input)?;
                Ok(core::array::from_fn(|i| output[i].clone()))
            },
        )
    }

    /// `acc + Σ e_j f_j` over the `terms` `(e_j, f_j)`, where `zero` is a cell
    /// constrained to zero.
    pub fn inner_product(
        &self,
        layouter: &mut impl Layouter<F>,
        zero: &AssignedNative<F>,
        acc: &AssignedExt<F>,
        terms: &[(AssignedExt<F>, AssignedNative<F>)],
    ) -> Result<AssignedExt<F>, Error> {
        let config = &self.config;
        layouter.assign_region(
            || "inner product",
            |mut region| {
                let mut acc = acc.clone();
                for (k, i) in [0, 1].iter().enumerate() {
                    acc.0[k].copy_advice(|| "acc", &mut region, config.advice[*i], 0)?;
                }
                for (row, chunk) in terms.chunks(INNER_PRODUCT_TERMS).enumerate() {
                    config.inner_product.enable(&mut region, row)?;
                    for j in 0..INNER_PRODUCT_TERMS {
                        let cols = [2, 3].map(|i| config.advice[i + 3 * j]);
                        // A padding term is `(0, 0)`, of `f` constrained to zero.
                        let f = match chunk.get(j) {
                            Some((e, f)) => {
                                for (e_i, col) in e.0.iter().zip(cols) {
                                    e_i.copy_advice(|| "e", &mut region, col, row)?;
                                }
                                f
                            }
                            None => {
                                for col in cols {
                                    region.assign_advice(
                                        || "e",
                                        col,
                                        row,
                                        || Value::known(F::ZERO),
                                    )?;
                                }
                                zero
                            }
                        };
                        f.copy_advice(|| "f", &mut region, config.advice[4 + 3 * j], row)?;
                    }
                    let next = (0..2).map(|i| {
                        let terms = chunk.iter().map(|(e, f)| e.0[i].value().copied() * f.value());
                        let v = terms.fold(acc.0[i].value().copied(), |a, t| a + t);
                        region.assign_advice(|| "acc", config.advice[i], row + 1, || v)
                    });
                    acc = AssignedExt(
                        next.map(|c| c.map(AssignedNative::from_cell))
                            .collect::<Result<Vec<_>, Error>>()?,
                    );
                }
                Ok(acc)
            },
        )
    }

    /// The product of `a` and `b` in the extension, in a region of 1 row.
    pub fn mul(
        &self,
        layouter: &mut impl Layouter<F>,
        a: &AssignedExt<F>,
        b: &AssignedExt<F>,
    ) -> Result<AssignedExt<F>, Error> {
        let config = &self.config;
        let product = a.value().zip(b.value()).map(|(a, b)| a * b);
        layouter.assign_region(
            || "extension product",
            |mut region| {
                config.mul.enable(&mut region, 0)?;
                for (i, cell) in a.0.iter().chain(&b.0).enumerate() {
                    cell.copy_advice(|| "factor", &mut region, config.advice[i], 0)?;
                }
                let coords = (0..2).map(|i| {
                    let v = product.map(|p| coord(p, i));
                    let cell = region.assign_advice(|| "product", config.advice[4 + i], 0, || v)?;
                    Ok(AssignedNative::from_cell(cell))
                });
                Ok(AssignedExt(coords.collect::<Result<_, Error>>()?))
            },
        )
    }

    /// `Σ_i coeffs[i] x^i`, where `zero` is a cell constrained to zero.
    pub fn horner(
        &self,
        layouter: &mut impl Layouter<F>,
        zero: &AssignedNative<F>,
        coeffs: &[AssignedExt<F>],
        x: &AssignedNative<F>,
    ) -> Result<AssignedExt<F>, Error> {
        let config = &self.config;
        // The coefficients from the highest, after zeros up to a multiple of
        // the coefficients per row.
        let padding = coeffs.len().next_multiple_of(HORNER_TERMS) - coeffs.len();
        let zero_ext = AssignedExt(vec![zero.clone(), zero.clone()]);
        let coeffs: Vec<_> =
            std::iter::repeat_n(&zero_ext, padding).chain(coeffs.iter().rev()).collect();
        layouter.assign_region(
            || "Horner",
            |mut region| {
                let mut acc = zero_ext.clone();
                for (i, cell) in acc.0.iter().enumerate() {
                    cell.copy_advice(|| "acc", &mut region, config.advice[1 + i], 0)?;
                }
                for (row, chunk) in coeffs.chunks(HORNER_TERMS).enumerate() {
                    config.horner.enable(&mut region, row)?;
                    x.copy_advice(|| "x", &mut region, config.advice[0], row)?;
                    for (j, c) in chunk.iter().enumerate() {
                        for (i, cell) in c.0.iter().enumerate() {
                            let col = config.advice[3 + 2 * j + i];
                            cell.copy_advice(|| "coeff", &mut region, col, row)?;
                        }
                    }
                    let value = chunk.iter().fold(acc.value(), |acc, c| {
                        acc.zip(x.value()).zip(c.value()).map(|((a, x), c)| a * x + c)
                    });
                    let coords = (0..2).map(|i| {
                        let v = value.map(|v| coord(v, i));
                        let col = config.advice[1 + i];
                        let cell = region.assign_advice(|| "acc", col, row + 1, || v)?;
                        Ok(AssignedNative::from_cell(cell))
                    });
                    acc = AssignedExt(coords.collect::<Result<_, Error>>()?);
                }
                Ok(acc)
            },
        )
    }

    /// The permutation of `input`, in a region of 2 rows.
    pub fn permute(
        &self,
        layouter: &mut impl Layouter<F>,
        input: &[AssignedNative<F>; WIDTH],
    ) -> Result<[AssignedNative<F>; WIDTH], Error> {
        layouter.assign_region(
            || "Poseidon permutation",
            |mut region| {
                for (i, cell) in input.iter().enumerate() {
                    cell.copy_advice(|| "input", &mut region, self.config.advice[i], 0)?;
                }
                let values = Value::from_iter(input.iter().map(|cell| cell.value().copied()));
                self.assign_permutation(&mut region, 0, values)
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use midnight_proofs::{
        circuit::SimpleFloorPlanner,
        dev::MockProver,
        plonk::{Circuit, Instance},
    };

    use super::*;

    #[derive(Clone, Default)]
    struct TestCircuit {
        input: [F; WIDTH],
    }

    impl Circuit<F> for TestCircuit {
        type Config = (PoseidonGoldilocksConfig, Column<Instance>);
        type FloorPlanner = SimpleFloorPlanner;
        type Params = ();

        fn without_witnesses(&self) -> Self {
            self.clone()
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
            let advice = core::array::from_fn(|_| meta.advice_column());
            let instance = meta.instance_column();
            meta.enable_equality(instance);
            (PoseidonGoldilocksChip::configure(meta, advice), instance)
        }

        fn synthesize(
            &self,
            (config, instance): Self::Config,
            mut layouter: impl Layouter<F>,
        ) -> Result<(), Error> {
            let advice = config.advice;
            let input = layouter.assign_region(
                || "input",
                |mut region| {
                    let cells = (0..WIDTH).map(|i| {
                        region.assign_advice(|| "x", advice[i], 0, || Value::known(self.input[i]))
                    });
                    cells.collect::<Result<Vec<_>, Error>>()
                },
            )?;
            let chip = PoseidonGoldilocksChip::new(config);
            let input: Vec<_> = input.into_iter().map(AssignedNative::from_cell).collect();
            let output = chip.permute(&mut layouter, &input.try_into().unwrap())?;
            for (i, cell) in output.iter().enumerate() {
                layouter.constrain_instance(cell.cell(), instance, i)?;
            }
            Ok(())
        }
    }

    #[test]
    fn test_permutation_circuit() {
        let input: [F; WIDTH] = core::array::from_fn(|i| F::from(3 * i as u64 + 1));
        let output = permutation(input).to_vec();
        let circuit = TestCircuit { input };
        MockProver::run(&circuit, vec![output.clone()]).unwrap().assert_satisfied();

        let mut cs = ConstraintSystem::default();
        TestCircuit::configure(&mut cs);
        assert_eq!(cs.degree(), 8);

        let mut wrong = output;
        wrong[5] += F::ONE;
        assert!(MockProver::run(&circuit, vec![wrong]).unwrap().verify().is_err());
    }
}
