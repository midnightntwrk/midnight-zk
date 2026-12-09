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

mod sponge;

use std::ops::{Add, Mul};

use ff::Field;
pub use midnight_curves::goldilocks::poseidon::{WIDTH, permutation};
use midnight_curves::goldilocks::{
    Goldilocks as F,
    poseidon::{HALF_FULL_ROUNDS, PARTIAL_ROUNDS, mds, round_constants},
};
use midnight_proofs::{
    circuit::{Layouter, Value},
    plonk::{Advice, Column, ConstraintSystem, Constraints, Error, Expression, Selector},
    poly::Rotation,
};
pub use sponge::{AssignedDigest, PoseidonGoldilocksSponge, RATE};

use crate::field::AssignedNative;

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
        PoseidonGoldilocksConfig { advice, selector }
    }

    /// The permutation of `input`, in a region of 2 rows.
    pub fn permute(
        &self,
        layouter: &mut impl Layouter<F>,
        input: &[AssignedNative<F>; WIDTH],
    ) -> Result<[AssignedNative<F>; WIDTH], Error> {
        let config = &self.config;
        let values = Value::from_iter(input.iter().map(|cell| cell.value().copied()));
        let values = values.map(|input: Vec<F>| {
            let mut cells = input.clone();
            run(&input, |x| {
                cells.push(x);
                x
            });
            cells
        });
        layouter.assign_region(
            || "Poseidon permutation",
            |mut region| {
                config.selector.enable(&mut region, 0)?;
                for (i, cell) in input.iter().enumerate() {
                    cell.copy_advice(|| "input", &mut region, config.advice[i], 0)?;
                }
                let mut output = vec![];
                for i in WIDTH..NB_CELLS {
                    let (row, col) = position(i);
                    let value = values.as_ref().map(|v| v[i]);
                    let cell =
                        region.assign_advice(|| "cell", config.advice[col], row, || value)?;
                    if i >= NB_CELLS - WIDTH {
                        output.push(AssignedNative::from_cell(cell));
                    }
                }
                Ok(output.try_into().unwrap())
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
