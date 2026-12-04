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

//! The Poseidon permutation over Goldilocks, as instantiated in Plonky2: a
//! state of 12 elements, the S-box `x^7`, 4 full rounds, 22 partial rounds and
//! 4 full rounds.
//!
//! A round adds the round constants to the state, applies the S-box to every
//! element (full rounds) or to the first one (partial rounds), and multiplies
//! the state by the MDS matrix.
//!
//! In-circuit, every step takes two rows of 12 advice columns: the state, and
//! then hints. The next state is on the row that follows. Every S-box input
//! `u` comes with its cube `c = u^3` as a hint, so that `u^7 = c^2 · u` keeps
//! the identities of degree 3.
//!
//! A full round is a step, whose hints are the cubes of the 12 S-box inputs.
//! Several partial rounds form a step, as their state is a linear function of
//! the step input and of the S-box outputs. Their hints are the S-box inputs
//! after the first one, followed by the cubes of all S-box inputs.

mod constants;

use constants::ROUND_CONSTANTS;
use ff::Field;
use midnight_curves::goldilocks::Goldilocks as F;
use midnight_proofs::{
    circuit::{AssignedCell, Layouter, Region, Value},
    plonk::{Advice, Column, ConstraintSystem, Constraints, Error, Expression, Fixed, Selector},
    poly::Rotation,
};

/// The number of elements of the state.
pub const WIDTH: usize = 12;

const HALF_FULL_ROUNDS: usize = 4;

/// The number of partial rounds of every partial step.
const PARTIAL_STEPS: [usize; 4] = [6, 6, 6, 4];

/// The first row of the circulant MDS matrix, to which `MDS_DIAG_0` is added
/// on the diagonal entry of the first row.
const MDS_CIRC: [u64; WIDTH] = [17, 15, 41, 16, 2, 28, 13, 13, 39, 18, 34, 20];
const MDS_DIAG_0: u64 = 8;

/// The number of rows of a permutation, its output included.
pub const PERMUTATION_ROWS: usize = 2 * (2 * HALF_FULL_ROUNDS + PARTIAL_STEPS.len()) + 1;

/// The entry `(r, i)` of the MDS matrix.
fn mds(r: usize, i: usize) -> F {
    let diag = if r == 0 && i == 0 { MDS_DIAG_0 } else { 0 };
    F::from(MDS_CIRC[(i + WIDTH - r) % WIDTH] + diag)
}

fn mds_layer<T: Clone>(state: &[T], linear: impl Fn(&[(F, &T)]) -> T) -> Vec<T> {
    let row = |r| linear(&(0..WIDTH).map(|i| (mds(r, i), &state[i])).collect::<Vec<_>>());
    (0..WIDTH).map(row).collect()
}

fn round_constants(round: usize) -> [F; WIDTH] {
    ROUND_CONSTANTS[round].map(F::from)
}

fn sbox(x: F) -> F {
    let x3 = x.square() * x;
    x3.square() * x
}

fn linear_value(terms: &[(F, &F)]) -> F {
    terms.iter().map(|(c, x)| *c * *x).sum()
}

/// The Poseidon permutation.
pub fn permutation(mut state: [F; WIDTH]) -> [F; WIDTH] {
    let mut round = 0;
    let full_rounds = |state: &mut [F; WIDTH], round: &mut usize| {
        for _ in 0..HALF_FULL_ROUNDS {
            let rc = round_constants(*round);
            let sboxed: Vec<_> = (0..WIDTH).map(|i| sbox(state[i] + rc[i])).collect();
            *state = mds_layer(&sboxed, linear_value).try_into().unwrap();
            *round += 1;
        }
    };
    full_rounds(&mut state, &mut round);
    for _ in PARTIAL_STEPS.iter().flat_map(|n| 0..*n) {
        let rc = round_constants(round);
        let mut added: Vec<_> = (0..WIDTH).map(|i| state[i] + rc[i]).collect();
        added[0] = sbox(added[0]);
        state = mds_layer(&added, linear_value).try_into().unwrap();
        round += 1;
    }
    full_rounds(&mut state, &mut round);
    state
}

/// An affine form in the step input `s_0, ..., s_11` and the S-box outputs
/// `p_0, p_1, ...` of a partial step.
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
}

/// The S-box inputs and the output of the partial step of `num` rounds
/// starting at round `round`, as forms in its input and S-box outputs.
fn partial_step_forms(round: usize, num: usize) -> (Vec<Form>, Vec<Form>) {
    let len = WIDTH + num;
    let mut state: Vec<_> = (0..WIDTH).map(|i| Form::var(i, len)).collect();
    let mut inputs = vec![];
    for j in 0..num {
        let rc = round_constants(round + j);
        state.iter_mut().zip(rc).for_each(|(f, c)| f.constant += c);
        inputs.push(state[0].clone());
        state[0] = Form::var(WIDTH + j, len);
        state = mds_layer(&state, Form::linear);
    }
    (inputs, state)
}

/// The columns and selectors of the [Poseidon chip](self).
#[derive(Clone, Debug)]
pub struct PoseidonGoldilocksConfig {
    advice: [Column<Advice>; WIDTH],
    fixed: [Column<Fixed>; WIDTH],
    full: Selector,
    /// The selector of the partial steps of every distinct number of rounds.
    partial: Vec<(usize, Selector)>,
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

    /// Configures the chip on `advice`, which must allow equality constraints,
    /// and `fixed`.
    pub fn configure(
        meta: &mut ConstraintSystem<F>,
        advice: [Column<Advice>; WIDTH],
        fixed: [Column<Fixed>; WIDTH],
    ) -> PoseidonGoldilocksConfig {
        let full = meta.selector();
        meta.create_gate("Poseidon full round", |meta| {
            let mut ids = vec![];
            let mut sboxed = vec![];
            for i in 0..WIDTH {
                let input = meta.query_advice(advice[i], Rotation::cur())
                    + meta.query_fixed(fixed[i], Rotation::cur());
                let cube = meta.query_advice(advice[i], Rotation::next());
                ids.push(cube.clone() - input.clone().square() * input.clone());
                sboxed.push(cube.square() * input);
            }
            for (r, col) in advice.iter().enumerate() {
                let output = meta.query_advice(*col, Rotation(2));
                let row = (0..WIDTH).map(|i| sboxed[i].clone() * Expression::Constant(mds(r, i)));
                ids.push(output - row.reduce(|a, b| a + b).unwrap());
            }
            Constraints::with_selector(full, ids)
        });

        let mut nums = PARTIAL_STEPS.to_vec();
        nums.sort_unstable();
        nums.dedup();
        let partial = nums.into_iter().map(|num| {
            let selector = meta.selector();
            let (inputs, outputs) = partial_step_forms(0, num);
            meta.create_gate("Poseidon partial rounds", |meta| {
                let s: Vec<_> =
                    (0..WIDTH).map(|i| meta.query_advice(advice[i], Rotation::cur())).collect();
                let [constants_cur, constants_next] =
                    [0, 1].map(|rot| fixed.map(|col| meta.query_fixed(col, Rotation(rot))));
                // The S-box inputs, their cubes and the S-box outputs.
                let mut u = vec![s[0].clone() + constants_next[WIDTH - 1].clone()];
                u.extend((0..num - 1).map(|j| meta.query_advice(advice[j], Rotation::next())));
                let c: Vec<_> = (0..num)
                    .map(|j| meta.query_advice(advice[num - 1 + j], Rotation::next()))
                    .collect();
                let p: Vec<_> = (0..num).map(|j| c[j].clone().square() * u[j].clone()).collect();
                let eval = |form: &Form, constant: Expression<F>| {
                    let vars = s.iter().chain(&p);
                    let terms = form.coeffs.iter().zip(vars).map(|(a, v)| v.clone() * *a);
                    terms.fold(constant, |acc, t| acc + t)
                };

                let mut ids: Vec<_> =
                    (0..num).map(|j| c[j].clone() - u[j].clone().square() * u[j].clone()).collect();
                for j in 1..num {
                    ids.push(u[j].clone() - eval(&inputs[j], constants_next[j - 1].clone()));
                }
                for (r, form) in outputs.iter().enumerate() {
                    let output = meta.query_advice(advice[r], Rotation(2));
                    ids.push(output - eval(form, constants_cur[r].clone()));
                }
                Constraints::with_selector(selector, ids)
            });
            (num, selector)
        });

        PoseidonGoldilocksConfig {
            advice,
            fixed,
            full,
            partial: partial.collect(),
        }
    }

    /// Assigns the first `len` values of `values` to row `offset`.
    fn assign_row(
        &self,
        region: &mut Region<'_, F>,
        values: &Value<Vec<F>>,
        offset: usize,
        len: usize,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        (0..len)
            .map(|i| {
                let value = values.as_ref().map(|v| v[i]);
                region.assign_advice(|| "state", self.config.advice[i], offset, || value)
            })
            .collect()
    }

    /// The permutation of `input`, in a region of [`PERMUTATION_ROWS`] rows.
    pub fn permute(
        &self,
        layouter: &mut impl Layouter<F>,
        input: &[AssignedCell<F, F>; WIDTH],
    ) -> Result<[AssignedCell<F, F>; WIDTH], Error> {
        let config = &self.config;
        layouter.assign_region(
            || "Poseidon permutation",
            |mut region| {
                for (i, cell) in input.iter().enumerate() {
                    cell.copy_advice(|| "input", &mut region, config.advice[i], 0)?;
                }
                let mut state: Value<Vec<F>> =
                    Value::from_iter(input.iter().map(|cell| cell.value().copied()));
                let mut round = 0;
                let mut offset = 0;
                let mut output = vec![];
                for step in 0..2 * HALF_FULL_ROUNDS + PARTIAL_STEPS.len() {
                    let partial =
                        step.checked_sub(HALF_FULL_ROUNDS).filter(|s| *s < PARTIAL_STEPS.len());
                    let (hints, next) = match partial {
                        None => {
                            let rc = round_constants(round);
                            config.full.enable(&mut region, offset)?;
                            for (i, c) in rc.iter().enumerate() {
                                region.assign_fixed(
                                    || "rc",
                                    config.fixed[i],
                                    offset,
                                    || Value::known(*c),
                                )?;
                            }
                            round += 1;
                            let inputs =
                                state.map(|s| (0..WIDTH).map(|i| s[i] + rc[i]).collect::<Vec<_>>());
                            let hints = inputs
                                .clone()
                                .map(|u| u.iter().map(|u| u.square() * u).collect::<Vec<_>>());
                            let next = inputs.map(|u| {
                                let sboxed: Vec<_> = u.into_iter().map(sbox).collect();
                                mds_layer(&sboxed, linear_value)
                            });
                            (hints, next)
                        }
                        Some(s) => {
                            let num = PARTIAL_STEPS[s];
                            let selector =
                                config.partial.iter().find(|(n, _)| *n == num).unwrap().1;
                            selector.enable(&mut region, offset)?;
                            let (inputs, outputs) = partial_step_forms(round, num);
                            for (r, form) in outputs.iter().enumerate() {
                                region.assign_fixed(
                                    || "constant",
                                    config.fixed[r],
                                    offset,
                                    || Value::known(form.constant),
                                )?;
                            }
                            for (j, form) in inputs.iter().enumerate().skip(1) {
                                region.assign_fixed(
                                    || "constant",
                                    config.fixed[j - 1],
                                    offset + 1,
                                    || Value::known(form.constant),
                                )?;
                            }
                            region.assign_fixed(
                                || "constant",
                                config.fixed[WIDTH - 1],
                                offset + 1,
                                || Value::known(inputs[0].constant),
                            )?;
                            let start = round;
                            round += num;
                            let values = state.map(|mut s| {
                                let mut u = vec![];
                                for j in 0..num {
                                    let rc = round_constants(start + j);
                                    s.iter_mut().zip(rc).for_each(|(x, c)| *x += c);
                                    u.push(s[0]);
                                    s[0] = sbox(s[0]);
                                    s = mds_layer(&s, linear_value);
                                }
                                let cubes = u.iter().map(|u| u.square() * u);
                                let hints: Vec<_> = u[1..].iter().copied().chain(cubes).collect();
                                (hints, s)
                            });
                            values.unzip()
                        }
                    };
                    let num_hints = partial.map_or(WIDTH, |s| 2 * PARTIAL_STEPS[s] - 1);
                    self.assign_row(&mut region, &hints, offset + 1, num_hints)?;
                    offset += 2;
                    output = self.assign_row(&mut region, &next, offset, WIDTH)?;
                    state = next;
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

    /// Plonky2's test vectors.
    #[test]
    fn test_vectors() {
        let neg_one = 0xffff_ffff_0000_0000;
        let vectors: [([u64; WIDTH], [u64; WIDTH]); 2] = [
            (
                [0; WIDTH],
                [
                    0x3c18a9786cb0b359,
                    0xc4055e3364a246c3,
                    0x7953db0ab48808f4,
                    0xc71603f33a1144ca,
                    0xd7709673896996dc,
                    0x46a84e87642f44ed,
                    0xd032648251ee0b3c,
                    0x1c687363b207df62,
                    0xdf8565563e8045fe,
                    0x40f5b37ff4254dae,
                    0xd070f637b431067c,
                    0x1792b1c4342109d7,
                ],
            ),
            (
                [neg_one; WIDTH],
                [
                    0xbe0085cfc57a8357,
                    0xd95af71847d05c09,
                    0xcf55a13d33c1c953,
                    0x95803a74f4530e82,
                    0xfcd99eb30a135df1,
                    0xe095905e913a3029,
                    0xde0392461b42919b,
                    0x7d3260e24e81d031,
                    0x10d3d0465d9deaa0,
                    0xa87571083dfc2a47,
                    0xe18263681e9958f8,
                    0xe28e96f1ae5e60d3,
                ],
            ),
        ];
        for (input, output) in vectors {
            assert_eq!(permutation(input.map(F::from)), output.map(F::from));
        }
        let input: [u64; WIDTH] = core::array::from_fn(|i| i as u64);
        let output = [
            0xd64e1e3efc5b8e9e,
            0x53666633020aaa47,
            0xd40285597c6a8825,
            0x613a4f81e81231d2,
            0x414754bfebd051f0,
            0xcb1f8980294a023f,
            0x6eb2a9e4d54a9d0f,
            0x1902bc3af467e056,
            0xf045d5eafdc6021f,
            0xe4150f77caaa3be5,
            0xc9bfd01d39b50cce,
            0x5c0a27fcb0e1459b,
        ];
        assert_eq!(permutation(input.map(F::from)), output.map(F::from));
    }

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
            let fixed = core::array::from_fn(|_| meta.fixed_column());
            advice.iter().for_each(|c| meta.enable_equality(*c));
            let instance = meta.instance_column();
            meta.enable_equality(instance);
            (
                PoseidonGoldilocksChip::configure(meta, advice, fixed),
                instance,
            )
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
        assert!(cs.degree() <= 5);

        let mut wrong = output;
        wrong[5] += F::ONE;
        assert!(MockProver::run(&circuit, vec![wrong]).unwrap().verify().is_err());
    }
}
