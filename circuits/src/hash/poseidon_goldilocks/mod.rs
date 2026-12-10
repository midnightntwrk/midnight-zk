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
//! The columns of the chip also hold the rows of other gates: Merkle paths, in
//! which the input of a permutation is the swap of the first elements of the
//! previous row and of a sibling held in the free cells of its second row,
//! Horner evaluations of native polynomials at points of the extension,
//! products in the extension, and Horner evaluations of polynomials over the
//! extension at native points.

mod sponge;

use std::ops::{Add, Mul};

use ff::{Field, PrimeField};
pub use midnight_curves::goldilocks::poseidon::{WIDTH, permutation};
use midnight_curves::{
    ff_ext::ExtensionField,
    goldilocks::{
        Goldilocks as F, GoldilocksExt2 as E,
        poseidon::{HALF_FULL_ROUNDS, PARTIAL_ROUNDS, mds, round_constants, trace},
    },
};
use midnight_proofs::{
    circuit::{Layouter, Region, Value},
    plonk::{Advice, Column, ConstraintSystem, Constraints, Error, Expression, Selector},
    poly::Rotation,
};
pub use sponge::{AssignedDigest, PoseidonGoldilocksSponge, RATE};

use crate::{
    field::{AssignedExt, AssignedNative, ExtMulConfig},
    types::{AssignedBit, InnerValue},
};

/// The number of groups of coefficients per row of a Horner evaluation at a
/// point of the extension, and the number of coefficients of a group.
const EXT_HORNER_GROUPS: usize = 4;
const EXT_HORNER_TERMS: usize = 6;

/// The column of the coefficient `j` of group `g` in a row of a Horner
/// evaluation at a point of the extension; `j = EXT_HORNER_TERMS` gives the
/// accumulator after the group.
fn ext_horner_column(g: usize, j: usize) -> usize {
    4 + (EXT_HORNER_TERMS + 2) * g + j
}

/// The coordinate `i` of `x`.
fn coord(x: E, i: usize) -> F {
    ExtensionField::<F>::coord(&x, i)
}

/// The number of coefficients of a Horner evaluation per row and polynomial.
const HORNER_TERMS: usize = 6;

/// The number of differences of a product of differences per row.
const DIFFERENCES: usize = 30;

/// The number of products in the extension per row.
const EXT_MUL_SLOTS: usize = 6;

/// The number of products asserted to be zero per row.
const ZERO_PRODUCTS: usize = 12;

/// The number of coefficients of a product of linear factors.
pub const LINEAR_FACTOR_SLOTS: usize = 32;

/// The log of the largest number of values folded by
/// [`PoseidonGoldilocksChip::fold`].
pub const LOG_MAX_FOLDING: u32 = 4;

/// The columns of `β`, `1 / first` and `first` in the rows of a fold.
const FOLD_BETA: usize = 2 << LOG_MAX_FOLDING;
const FOLD_FIRST_INV: usize = FOLD_BETA + 2;
const FOLD_FIRST: usize = FOLD_BETA + 3;

/// The number of points of a coset evaluation, at most twice as many
/// coefficients.
const COSET_SIZE: usize = 1 << LOG_MAX_FOLDING;

/// The point at position `j` of the subgroup of order `2^log_n`, in
/// bit-reversed order.
fn subgroup_point(log_n: u32, j: usize) -> F {
    let root = F::ROOT_OF_UNITY.pow_vartime([1u64 << (F::S - log_n)]);
    root.pow_vartime([(j.reverse_bits() >> (usize::BITS - log_n)) as u64])
}

/// The number of polynomials of a Horner evaluation.
const HORNER_POLYS: usize = 2;

/// The column of the coordinate `i` of the coefficient `j` of polynomial `p`
/// in a row of a Horner evaluation.
fn horner_column(p: usize, j: usize, i: usize) -> usize {
    1 + 2 * HORNER_POLYS + 2 * (HORNER_TERMS * p + j) + i
}

/// The number of cells of a permutation, its input and output included.
const NB_CELLS: usize = WIDTH * (2 * HALF_FULL_ROUNDS + 2) + PARTIAL_ROUNDS - 1;

/// The number of advice columns of the chip.
pub const NB_POSEIDON_COLS: usize = WIDTH + (NB_CELLS + 5 - 2 * WIDTH).div_ceil(2);

/// The first of the 5 free columns of the second row of a permutation, which
/// hold the sibling and the bit of a Merkle node.
const SIBLING_COL: usize = NB_CELLS - NB_POSEIDON_COLS;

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
fn partial_forms() -> &'static (Vec<Form>, Vec<Form>) {
    static FORMS: std::sync::OnceLock<(Vec<Form>, Vec<Form>)> = std::sync::OnceLock::new();
    FORMS.get_or_init(|| {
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
    })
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
    ext_horner: Selector,
    ext_mul: ExtMulConfig,
    horner: Selector,
    quotient: Selector,
    zero_products: Selector,
    linear_factor: Selector,
    interpolation: Selector,
    fold: [Selector; LOG_MAX_FOLDING as usize],
    coset_eval: [Selector; 2],
    differences: Selector,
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
        let copied = horner_column(HORNER_POLYS - 1, HORNER_TERMS - 1, 1) + 1;
        let copied = copied
            .max(2 + LINEAR_FACTOR_SLOTS)
            .max(ext_horner_column(EXT_HORNER_GROUPS - 1, EXT_HORNER_TERMS));
        let copied = copied.max(FOLD_FIRST + 1);
        advice[..copied.max(WIDTH)].iter().for_each(|c| meta.enable_equality(*c));
        meta.enable_equality(advice[SIBLING_COL + 4]);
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

        // The input of the compression of a Merkle node, the first 4 elements
        // of the previous row, with its sibling and bit in the next row.
        let swap = meta.selector();
        meta.create_gate("Merkle node", |meta| {
            let [prev, cur, next] =
                [-1, 0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let (sibling, bit) = (
                &next[SIBLING_COL..SIBLING_COL + 4],
                next[SIBLING_COL + 4].clone(),
            );
            let mut ids = vec![];
            for i in 0..4 {
                let left = prev[i].clone() + bit.clone() * (sibling[i].clone() - prev[i].clone());
                ids.push(cur[i].clone() - left.clone());
                ids.push(cur[4 + i].clone() - (prev[i].clone() + sibling[i].clone() - left));
                ids.push(cur[8 + i].clone());
            }
            Constraints::with_selector(swap, ids)
        });

        let ext_mul = ExtMulConfig::configure(meta, &advice[..EXT_MUL_SLOTS * 6]);
        let x: E = ExtensionField::<F>::from_coords(&[F::ZERO, F::ONE]);
        let w = coord(x.square(), 0);
        let mul = |a: [Expression<F>; 2], b: [Expression<F>; 2]| {
            [
                a[0].clone() * b[0].clone() + a[1].clone() * b[1].clone() * w,
                a[0].clone() * b[1].clone() + a[1].clone() * b[0].clone(),
            ]
        };

        // An accumulator `acc` and a point `α` in the extension, then groups
        // of coefficients `c_1, c_2, ...`, each followed by
        // `(((acc α + c_1) α + c_2) α + ...)`, the accumulator of the next
        // group; that of the last group is on the next row.
        let ext_horner = meta.selector();
        meta.create_gate("Horner in the extension", |meta| {
            let [cur, next] = [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let alpha = [cur[2].clone(), cur[3].clone()];
            let mut acc = [cur[0].clone(), cur[1].clone()];
            let mut ids = vec![];
            for g in 0..EXT_HORNER_GROUPS {
                for j in 0..EXT_HORNER_TERMS {
                    let [c0, c1] = mul(acc, alpha.clone());
                    acc = [c0 + cur[ext_horner_column(g, j)].clone(), c1];
                }
                let out = match g + 1 < EXT_HORNER_GROUPS {
                    true => ext_horner_column(g, EXT_HORNER_TERMS),
                    false => 0,
                };
                let row = if g + 1 < EXT_HORNER_GROUPS {
                    &cur
                } else {
                    &next
                };
                let out = [row[out].clone(), row[out + 1].clone()];
                ids.extend(out.iter().zip(&acc).map(|(o, a)| o.clone() - a.clone()));
                acc = out;
            }
            Constraints::with_selector(ext_horner, ids)
        });

        // A point `x`, and per polynomial an accumulator `acc` and coefficients
        // `c_1, c_2, ...`, then `(((acc x + c_1) x + c_2) x + ...)` on the next
        // row.
        let horner = meta.selector();
        meta.create_gate("Horner", |meta| {
            let [cur, next] = [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let ids = (0..2 * HORNER_POLYS).map(|t| {
                let (p, i) = (t / 2, t % 2);
                let acc = (0..HORNER_TERMS).fold(cur[1 + t].clone(), |acc, j| {
                    acc * cur[0].clone() + cur[horner_column(p, j, i)].clone()
                });
                next[1 + t].clone() - acc
            });
            Constraints::with_selector(horner, ids.collect::<Vec<_>>())
        });

        // A point `x` and a factor `p` of `y = p q`, then `r`, `s`, `o`, `w`,
        // `b`, `v`, `g`, `u`, `z` and `f` in the extension, then the factor `q`,
        // such that, for `d = (x - o) v` and `a = b (x - o) + w v`,
        // `z = u d (1 - r x) - 1` and `f = (g - a) (1 - s y) u`.
        let quotient = meta.selector();
        meta.create_gate("quotient point", |meta| {
            let c: Vec<_> =
                (0..23).map(|i| meta.query_advice(advice[i], Rotation::cur())).collect();
            let ext = |i: usize| [c[i].clone(), c[i + 1].clone()];
            let one = || Expression::Constant(F::ONE);
            let add = |a: [Expression<F>; 2], b: [Expression<F>; 2]| {
                [a[0].clone() + b[0].clone(), a[1].clone() + b[1].clone()]
            };
            let one_minus = |a: [Expression<F>; 2], t: &Expression<F>| {
                [
                    one() - a[0].clone() * t.clone(),
                    -(a[1].clone() * t.clone()),
                ]
            };
            let [r, s, o, w_out, b, v, g, u, z, f] = [2, 4, 6, 8, 10, 12, 14, 16, 18, 20].map(ext);
            let x_minus_o = [c[0].clone() - o[0].clone(), -o[1].clone()];
            let d = mul(x_minus_o.clone(), v.clone());
            let a = add(mul(b, x_minus_o), mul(w_out, v));
            let product = mul(u.clone(), mul(d, one_minus(r, &c[0])));
            let diff = [g[0].clone() - a[0].clone(), g[1].clone() - a[1].clone()];
            let fraction = mul(mul(diff, one_minus(s, &(c[1].clone() * c[22].clone()))), u);
            let ids = vec![
                z[0].clone() - product[0].clone() + one(),
                z[1].clone() - product[1].clone(),
                f[0].clone() - fraction[0].clone(),
                f[1].clone() - fraction[1].clone(),
            ];
            Constraints::with_selector(quotient, ids)
        });

        // Factors `c` and `t`, and coefficients `v_m`, then the coefficients
        // of `(c X + t) Σ v_m X^m` on the next row.
        let linear_factor = meta.selector();
        meta.create_gate("linear factor", |meta| {
            let [cur, next] = [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let ids = (0..LINEAR_FACTOR_SLOTS).map(|m| {
                let high = match m {
                    0 => Expression::Constant(F::ZERO),
                    _ => cur[0].clone() * cur[1 + m].clone(),
                };
                next[2 + m].clone() - cur[1].clone() * cur[2 + m].clone() - high
            });
            Constraints::with_selector(linear_factor, ids.collect::<Vec<_>>())
        });

        // A bit `k`, a point `x`, and `b`, `o` and `g` in the extension, such
        // that `k (b (x - o) - g) = 0`.
        let interpolation = meta.selector();
        meta.create_gate("interpolation", |meta| {
            let c: Vec<_> = (0..8).map(|i| meta.query_advice(advice[i], Rotation::cur())).collect();
            let (x0, x1) = (c[1].clone() - c[4].clone(), -c[5].clone());
            let ids = vec![
                c[0].clone()
                    * (c[2].clone() * x0.clone() + c[3].clone() * x1.clone() * w - c[6].clone()),
                c[0].clone() * (c[2].clone() * x1 + c[3].clone() * x0 - c[7].clone()),
            ];
            Constraints::with_selector(interpolation, ids)
        });

        // A point `a`, a product `p` and points `b_k`, then the products
        // `p Π_{i ≤ k} (a - b_i)` on the next row.
        let differences = meta.selector();
        meta.create_gate("differences", |meta| {
            let [cur, next] = [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let ids = (0..DIFFERENCES).map(|k| {
                let previous = if k == 0 {
                    cur[1].clone()
                } else {
                    next[1 + k].clone()
                };
                next[2 + k].clone() - previous * (cur[0].clone() - cur[2 + k].clone())
            });
            Constraints::with_selector(differences, ids.collect::<Vec<_>>())
        });

        // Triples `(a, b, c)` such that `a (b - c) = 0`.
        let zero_products = meta.selector();
        meta.create_gate("zero products", |meta| {
            let ids = (0..ZERO_PRODUCTS).map(|k| {
                let [a, b, c] =
                    [0, 1, 2].map(|i| meta.query_advice(advice[3 * k + i], Rotation::cur()));
                a * (b - c)
            });
            Constraints::with_selector(zero_products, ids.collect::<Vec<_>>())
        });

        // `n` values at the points `first · c_j`, `β`, `1 / first` and `first`,
        // then on the next row the `n / 2` values folded with `β` and the
        // squares of the others, where the `c_j` are the subgroup of order `n`
        // in bit-reversed order.
        // The coefficients `p_0, p_1, ...` of a polynomial, a point `c` and its
        // powers `c^2, ..., c^n`, then the coefficients `p_n, p_(n+1), ...` and
        // the terms `a_t = c^t (p_t + c^n p_(n+t))` on the next row. The values
        // of the polynomial at the points `c ω_s`, with `ω_s` the `n`-th roots of
        // unity, are then `Σ_t ω_s^t a_t`, on the row after the terms.
        let coset_eval = [meta.selector(), meta.selector()];
        meta.create_gate("coset terms", |meta| {
            let [cur, next] = [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let power = |t: usize| cur[2 * COSET_SIZE + t - 1].clone();
            let mut ids: Vec<_> =
                (2..=COSET_SIZE).map(|t| power(t) - power(t - 1) * power(1)).collect();
            for t in 0..COSET_SIZE {
                ids.extend((0..2).map(|i| {
                    let a = cur[2 * t + i].clone() + power(COSET_SIZE) * next[2 * t + i].clone();
                    let a = if t == 0 { a } else { a * power(t) };
                    next[2 * (COSET_SIZE + t) + i].clone() - a
                }));
            }
            Constraints::with_selector(coset_eval[0], ids)
        });
        meta.create_gate("coset sums", |meta| {
            let [cur, next] = [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let ids = (0..COSET_SIZE).flat_map(|s| {
                let w = subgroup_point(LOG_MAX_FOLDING, s);
                let (cur, next) = (&cur, &next);
                (0..2).map(move |i| {
                    let terms = (0..COSET_SIZE)
                        .map(|t| cur[2 * (COSET_SIZE + t) + i].clone() * w.pow_vartime([t as u64]));
                    next[2 * s + i].clone() - terms.reduce(|a, b| a + b).unwrap()
                })
            });
            Constraints::with_selector(coset_eval[1], ids.collect::<Vec<_>>())
        });

        let fold = core::array::from_fn(|t| {
            let log_n = t as u32 + 1;
            let selector = meta.selector();
            meta.create_gate("fold", |meta| {
                let [cur, next] =
                    [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
                let ext = |row: &[Expression<F>; NB_POSEIDON_COLS], i: usize| {
                    [row[i].clone(), row[i + 1].clone()]
                };
                let mul = |a: [Expression<F>; 2], b: [Expression<F>; 2]| {
                    [
                        a[0].clone() * b[0].clone() + a[1].clone() * b[1].clone() * w,
                        a[0].clone() * b[1].clone() + a[1].clone() * b[0].clone(),
                    ]
                };
                let beta = ext(&cur, FOLD_BETA);
                let x_inv = cur[FOLD_FIRST_INV].clone();
                let mut ids = vec![];
                for j in 0..1 << (log_n - 1) {
                    let (a, b) = (ext(&cur, 4 * j), ext(&cur, 4 * j + 2));
                    let k = (subgroup_point(log_n, 2 * j).invert().unwrap()) * F::TWO_INV;
                    let d = [a[0].clone() - b[0].clone(), a[1].clone() - b[1].clone()];
                    let product = mul(beta.clone(), d);
                    ids.extend((0..2).map(|i| {
                        next[2 * j + i].clone()
                            - (a[i].clone() + b[i].clone()) * F::TWO_INV
                            - product[i].clone() * x_inv.clone() * k
                    }));
                }
                let square = mul(beta.clone(), beta);
                ids.extend((0..2).map(|i| next[FOLD_BETA + i].clone() - square[i].clone()));
                ids.extend(
                    [FOLD_FIRST_INV, FOLD_FIRST]
                        .map(|c| next[c].clone() - cur[c].clone() * cur[c].clone()),
                );
                Constraints::with_selector(selector, ids)
            });
            selector
        });

        PoseidonGoldilocksConfig {
            advice,
            selector,
            swap,
            ext_horner,
            ext_mul,
            horner,
            quotient,
            zero_products,
            linear_factor,
            interpolation,
            fold,
            coset_eval,
            differences,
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
            let t = trace(input.clone().try_into().unwrap());
            let (first, last) = t.full_rounds.split_at(HALF_FULL_ROUNDS);
            let cells = input.iter().chain(first.as_flattened()).chain(&t.sbox_inputs[1..]);
            cells
                .chain(&t.partial_rounds)
                .chain(last.as_flattened())
                .copied()
                .collect::<Vec<_>>()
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

    /// The root of the Merkle tree in which the leaf of `values` has the path
    /// `siblings`, with the children of a node swapped if its bit of `bits` is
    /// set, and the cells of `values`, in one region: the leaf is hashed as by
    /// [`Self::hash_leaf`], and every node in 2 rows below the previous one.
    /// Here `zero` and `one` are cells constrained to those constants.
    pub fn leaf_root(
        &self,
        layouter: &mut impl Layouter<F>,
        (zero, one): (&AssignedNative<F>, &AssignedNative<F>),
        values: &[Value<F>],
        bits: &[AssignedBit<F>],
        siblings: &[Value<[F; 4]>],
    ) -> Result<(AssignedDigest, Vec<AssignedNative<F>>), Error> {
        assert!(!values.is_empty(), "a leaf holds values");
        let config = &self.config;
        layouter.assign_region(
            || "Merkle path",
            |mut region| {
                let mut cells = vec![];
                let mut state: Vec<AssignedNative<F>> =
                    (0..WIDTH).map(|i| if i == RATE { one } else { zero }.clone()).collect();
                let mut offset = 0;
                for chunk in values.chunks(RATE) {
                    for (i, v) in chunk.iter().enumerate() {
                        let cell =
                            region.assign_advice(|| "value", config.advice[i], offset, || *v)?;
                        state[i] = AssignedNative::from_cell(cell);
                        cells.push(state[i].clone());
                    }
                    for (i, cell) in state.iter().enumerate().skip(chunk.len()) {
                        cell.copy_advice(|| "state", &mut region, config.advice[i], offset)?;
                    }
                    let input =
                        Value::<Vec<F>>::from_iter(state.iter().map(|c| c.value().copied()));
                    state = self.assign_permutation(&mut region, offset, input)?.to_vec();
                    offset += 2;
                }
                let mut node: AssignedDigest = core::array::from_fn(|i| state[i].clone());
                for (bit, sibling) in bits.iter().zip(siblings) {
                    config.swap.enable(&mut region, offset)?;
                    for i in 0..4 {
                        let v = sibling.map(|s| s[i]);
                        region.assign_advice(
                            || "sibling",
                            config.advice[SIBLING_COL + i],
                            offset + 1,
                            || v,
                        )?;
                    }
                    let bit: AssignedNative<F> = bit.clone().into();
                    bit.copy_advice(
                        || "bit",
                        &mut region,
                        config.advice[SIBLING_COL + 4],
                        offset + 1,
                    )?;
                    let node_value =
                        Value::<Vec<F>>::from_iter(node.iter().map(|c| c.value().copied()));
                    let input = (node_value.zip(*sibling).zip(bit.value())).map(|((n, s), b)| {
                        let (l, r) = if *b == F::ONE {
                            (s.to_vec(), n)
                        } else {
                            (n, s.to_vec())
                        };
                        [l, r, vec![F::ZERO; WIDTH - 8]].concat()
                    });
                    for i in 0..WIDTH {
                        let v = input.as_ref().map(|v| v[i]);
                        region.assign_advice(|| "input", config.advice[i], offset, || v)?;
                    }
                    let output = self.assign_permutation(&mut region, offset, input)?;
                    node = core::array::from_fn(|i| output[i].clone());
                    offset += 2;
                }
                Ok((node, cells))
            },
        )
    }

    /// `Σ_j α^{n-1-j} c_j` over the `n` coefficients `c_j`, where `zero` is a
    /// cell constrained to zero.
    pub fn ext_horner(
        &self,
        layouter: &mut impl Layouter<F>,
        zero: &AssignedNative<F>,
        alpha: &AssignedExt<F>,
        coeffs: &[AssignedNative<F>],
    ) -> Result<AssignedExt<F>, Error> {
        let config = &self.config;
        let per_row = EXT_HORNER_GROUPS * EXT_HORNER_TERMS;
        let padding = (per_row - coeffs.len() % per_row) % per_row;
        let coeffs: Vec<_> = std::iter::repeat_n(zero, padding).chain(coeffs).collect();
        let alpha_v = alpha.0[0]
            .value()
            .zip(alpha.0[1].value())
            .map(|(a, b)| E::from_coords(&[*a, *b]));
        layouter.assign_region(
            || "Horner in the extension",
            |mut region| {
                let mut acc: Vec<_> = (0..2)
                    .map(|i| zero.copy_advice(|| "acc", &mut region, config.advice[i], 0))
                    .collect::<Result<_, _>>()?;
                let mut v = Value::known(E::ZERO);
                for (row, chunk) in coeffs.chunks(per_row).enumerate() {
                    config.ext_horner.enable(&mut region, row)?;
                    for (i, a) in alpha.0.iter().enumerate() {
                        a.copy_advice(|| "α", &mut region, config.advice[2 + i], row)?;
                    }
                    for (g, group) in chunk.chunks(EXT_HORNER_TERMS).enumerate() {
                        for (j, c) in group.iter().enumerate() {
                            let col = config.advice[ext_horner_column(g, j)];
                            c.copy_advice(|| "c", &mut region, col, row)?;
                            v = v * alpha_v + c.value().map(|c| E::from_coords(&[*c, F::ZERO]));
                        }
                        let (col, at) = match g + 1 < EXT_HORNER_GROUPS {
                            true => (ext_horner_column(g, EXT_HORNER_TERMS), row),
                            false => (0, row + 1),
                        };
                        acc = (0..2)
                            .map(|i| {
                                let c = v.map(|v| coord(v, i));
                                let col = config.advice[col + i];
                                region
                                    .assign_advice(|| "acc", col, at, || c)
                                    .map(AssignedNative::from_cell)
                            })
                            .collect::<Result<_, _>>()?;
                    }
                }
                Ok(AssignedExt(acc))
            },
        )
    }

    /// The gate for products in the extension, on the columns of the chip.
    pub fn ext_mul(&self) -> &ExtMulConfig {
        &self.config.ext_mul
    }

    /// `Σ_i p[i] x^i` at the points `x = c ω_s`, with `ω_s` the
    /// [`COSET_SIZE`]-th roots of unity in bit-reversed order, for `p` of at
    /// most `2 COSET_SIZE` coefficients, where `zero` is a cell constrained to
    /// zero.
    pub fn coset_eval(
        &self,
        layouter: &mut impl Layouter<F>,
        zero: &AssignedNative<F>,
        p: &[AssignedExt<F>],
        c: &AssignedNative<F>,
    ) -> Result<Vec<AssignedExt<F>>, Error> {
        assert!(
            p.len() <= 2 * COSET_SIZE,
            "too many coefficients for a coset evaluation"
        );
        let config = &self.config;
        layouter.assign_region(
            || "coset evaluation",
            |mut region| {
                config.coset_eval[0].enable(&mut region, 0)?;
                config.coset_eval[1].enable(&mut region, 1)?;
                for j in 0..2 * COSET_SIZE {
                    for i in 0..2 {
                        let cell = p.get(j).map_or(zero, |e| &e.0[i]);
                        let col = config.advice[2 * (j % COSET_SIZE) + i];
                        cell.copy_advice(|| "p", &mut region, col, j / COSET_SIZE)?;
                    }
                }
                c.copy_advice(|| "c", &mut region, config.advice[2 * COSET_SIZE], 0)?;
                let c = c.value().copied();
                for t in 2..=COSET_SIZE {
                    let v = c.map(|c| c.pow_vartime([t as u64]));
                    region.assign_advice(
                        || "c^t",
                        config.advice[2 * COSET_SIZE + t - 1],
                        0,
                        || v,
                    )?;
                }
                let p: Value<Vec<E>> = p.iter().map(|e| e.value()).collect();
                for t in 0..COSET_SIZE {
                    let a = p.as_ref().zip(c).map(|(p, c)| {
                        let at = |j: usize| p.get(j).copied().unwrap_or(E::ZERO);
                        (at(t) + at(COSET_SIZE + t) * E::from(c.pow_vartime([COSET_SIZE as u64])))
                            * E::from(c.pow_vartime([t as u64]))
                    });
                    for i in 0..2 {
                        let col = config.advice[2 * (COSET_SIZE + t) + i];
                        region.assign_advice(|| "a_t", col, 1, || a.map(|a| coord(a, i)))?;
                    }
                }
                (0..COSET_SIZE)
                    .map(|s| {
                        let x = c.map(|c| c * subgroup_point(LOG_MAX_FOLDING, s));
                        let v = p.as_ref().zip(x).map(|(p, x)| {
                            p.iter().rev().fold(E::ZERO, |acc, a| acc * E::from(x) + a)
                        });
                        let cells = (0..2)
                            .map(|i| {
                                let col = config.advice[2 * s + i];
                                let cell = region.assign_advice(
                                    || "p(x)",
                                    col,
                                    2,
                                    || v.map(|v| coord(v, i)),
                                )?;
                                Ok(AssignedNative::from_cell(cell))
                            })
                            .collect::<Result<Vec<_>, Error>>()?;
                        Ok(AssignedExt(cells))
                    })
                    .collect()
            },
        )
    }

    /// `Σ_i p[i] x^i` for every polynomial `p` of `polys`, at most
    /// [`HORNER_POLYS`], where `zero` is a cell constrained to zero.
    pub fn horner(
        &self,
        layouter: &mut impl Layouter<F>,
        zero: &AssignedNative<F>,
        polys: &[&[AssignedExt<F>]],
        x: &AssignedNative<F>,
    ) -> Result<Vec<AssignedExt<F>>, Error> {
        assert!(
            polys.len() <= HORNER_POLYS,
            "too many polynomials for a Horner evaluation"
        );
        let config = &self.config;
        // The coefficients from the highest, after zeros up to a common
        // multiple of the coefficients per row.
        let len = polys.iter().map(|p| p.len()).max().unwrap_or(0).next_multiple_of(HORNER_TERMS);
        let zero_ext = AssignedExt(vec![zero.clone(), zero.clone()]);
        let count = polys.len();
        let polys: Vec<Vec<_>> = (0..HORNER_POLYS)
            .map(|p| {
                let coeffs = polys.get(p).copied().unwrap_or(&[]);
                let padding = std::iter::repeat_n(&zero_ext, len - coeffs.len());
                padding.chain(coeffs.iter().rev()).collect()
            })
            .collect();
        layouter.assign_region(
            || "Horner",
            |mut region| {
                let mut accs = vec![zero_ext.clone(); HORNER_POLYS];
                for (t, cell) in accs.iter().flat_map(|a| &a.0).enumerate() {
                    cell.copy_advice(|| "acc", &mut region, config.advice[1 + t], 0)?;
                }
                for row in 0..len / HORNER_TERMS {
                    config.horner.enable(&mut region, row)?;
                    x.copy_advice(|| "x", &mut region, config.advice[0], row)?;
                    for (p, (coeffs, acc)) in polys.iter().zip(accs.iter_mut()).enumerate() {
                        let chunk = &coeffs[HORNER_TERMS * row..HORNER_TERMS * (row + 1)];
                        for (j, c) in chunk.iter().enumerate() {
                            for (i, cell) in c.0.iter().enumerate() {
                                let col = config.advice[horner_column(p, j, i)];
                                cell.copy_advice(|| "coeff", &mut region, col, row)?;
                            }
                        }
                        let value = chunk.iter().fold(acc.value(), |acc, c| {
                            acc.zip(x.value()).zip(c.value()).map(|((a, x), c)| a * x + c)
                        });
                        let coords = (0..2).map(|i| {
                            let v = value.map(|v| coord(v, i));
                            let col = config.advice[1 + 2 * p + i];
                            let cell = region.assign_advice(|| "acc", col, row + 1, || v)?;
                            Ok(AssignedNative::from_cell(cell))
                        });
                        *acc = AssignedExt(coords.collect::<Result<_, Error>>()?);
                    }
                }
                Ok(accs[..count].to_vec())
            },
        )
    }

    /// `(f, z)` for `f = (g - a) (1 - s y) / (d (1 - r x))`, which is
    /// well-defined if `z` is zero, where `y = p q`, `d = (x - o) v` and
    /// `a = b (x - o) + w v`.
    #[allow(clippy::too_many_arguments)]
    pub fn quotient_point(
        &self,
        layouter: &mut impl Layouter<F>,
        (x, (p, q)): (&AssignedNative<F>, (&AssignedNative<F>, &AssignedNative<F>)),
        (r, s): (&AssignedExt<F>, &AssignedExt<F>),
        (o, w): (&AssignedExt<F>, &AssignedExt<F>),
        (b, v): (&AssignedExt<F>, &AssignedExt<F>),
        g: &AssignedExt<F>,
    ) -> Result<(AssignedExt<F>, AssignedExt<F>), Error> {
        let config = &self.config;
        let one_minus = |r: Value<E>, x: Value<F>| r.zip(x).map(|(r, x)| E::ONE - r * E::from(x));
        let x_minus_o = x.value().zip(o.value()).map(|(x, o)| E::from(*x) - o);
        let d = x_minus_o * v.value();
        let a = b.value() * x_minus_o + w.value() * v.value();
        let denominator = d * one_minus(r.value(), x.value().copied());
        let u = denominator.map(|d| d.invert().unwrap_or(E::ZERO));
        let z = (denominator * u).map(|p| p - E::ONE);
        let y = p.value().zip(q.value()).map(|(p, q)| *p * q);
        let f = (g.value() - a) * one_minus(s.value(), y) * u;
        layouter.assign_region(
            || "quotient point",
            |mut region| {
                config.quotient.enable(&mut region, 0)?;
                x.copy_advice(|| "x", &mut region, config.advice[0], 0)?;
                p.copy_advice(|| "p", &mut region, config.advice[1], 0)?;
                q.copy_advice(|| "q", &mut region, config.advice[22], 0)?;
                for (k, e) in [r, s, o, w, b, v, g].into_iter().enumerate() {
                    for (i, cell) in e.0.iter().enumerate() {
                        cell.copy_advice(|| "input", &mut region, config.advice[2 + 2 * k + i], 0)?;
                    }
                }
                let mut assign = |value: Value<E>, col: usize| {
                    let coords = (0..2).map(|i| {
                        let v = value.map(|v| coord(v, i));
                        let cell =
                            region.assign_advice(|| "output", config.advice[col + i], 0, || v)?;
                        Ok(AssignedNative::from_cell(cell))
                    });
                    Ok::<_, Error>(AssignedExt(coords.collect::<Result<_, Error>>()?))
                };
                assign(u, 16)?;
                Ok((assign(f, 20)?, assign(z, 18)?))
            },
        )
    }

    /// The coefficients of `Π_j (c_j X + t_j)` over the pairs `(c_j, t_j)` of
    /// `factors`, at most [`LINEAR_FACTOR_SLOTS`] of them.
    pub fn linear_factors(
        &self,
        layouter: &mut impl Layouter<F>,
        (zero, one): (&AssignedNative<F>, &AssignedNative<F>),
        factors: &[(AssignedNative<F>, AssignedNative<F>)],
    ) -> Result<Vec<AssignedNative<F>>, Error> {
        assert!(
            factors.len() < LINEAR_FACTOR_SLOTS,
            "too many linear factors"
        );
        let config = &self.config;
        layouter.assign_region(
            || "linear factors",
            |mut region| {
                let mut v: Vec<AssignedNative<F>> = (0..LINEAR_FACTOR_SLOTS)
                    .map(|m| {
                        let cell = if m == 0 { one } else { zero };
                        cell.copy_advice(|| "v", &mut region, config.advice[2 + m], 0)
                    })
                    .collect::<Result<_, Error>>()?;
                for (row, (c, t)) in factors.iter().enumerate() {
                    config.linear_factor.enable(&mut region, row)?;
                    c.copy_advice(|| "c", &mut region, config.advice[0], row)?;
                    t.copy_advice(|| "t", &mut region, config.advice[1], row)?;
                    v = (0..LINEAR_FACTOR_SLOTS)
                        .map(|m| {
                            let high = match m {
                                0 => Value::known(F::ZERO),
                                _ => c.value().zip(v[m - 1].value()).map(|(c, v)| *c * v),
                            };
                            let value = t.value().zip(v[m].value()).map(|(t, v)| *t * v) + high;
                            let col = config.advice[2 + m];
                            Ok(AssignedNative::from_cell(region.assign_advice(
                                || "v",
                                col,
                                row + 1,
                                || value,
                            )?))
                        })
                        .collect::<Result<_, Error>>()?;
                }
                v.truncate(factors.len() + 1);
                Ok(v)
            },
        )
    }

    /// `values` at the points `first · c_j` folded with `β` down to one
    /// value, by halves, and `first` to the power of their number, which is
    /// at most `2^LOG_MAX_FOLDING`, where the `c_j` are the subgroup of that
    /// order in bit-reversed order.
    pub fn fold(
        &self,
        layouter: &mut impl Layouter<F>,
        values: &[AssignedExt<F>],
        beta: &AssignedExt<F>,
        (first, first_inv): (&AssignedNative<F>, &AssignedNative<F>),
    ) -> Result<(AssignedExt<F>, AssignedNative<F>), Error> {
        let config = &self.config;
        let log_n = values.len().trailing_zeros();
        assert!(
            values.len().is_power_of_two() && log_n <= LOG_MAX_FOLDING,
            "unsupported folding"
        );
        layouter.assign_region(
            || "fold",
            |mut region| {
                let mut copy = |cell: &AssignedNative<F>, col: usize| {
                    cell.copy_advice(|| "input", &mut region, config.advice[col], 0).map(|_| ())
                };
                for (j, v) in values.iter().enumerate() {
                    v.0.iter().enumerate().try_for_each(|(i, c)| copy(c, 2 * j + i))?;
                }
                beta.0.iter().enumerate().try_for_each(|(i, c)| copy(c, FOLD_BETA + i))?;
                copy(first_inv, FOLD_FIRST_INV)?;
                copy(first, FOLD_FIRST)?;
                let mut values: Vec<Value<E>> = values.iter().map(|v| v.value()).collect();
                let (mut beta, mut x_inv, mut x) = (
                    beta.value(),
                    first_inv.value().copied(),
                    first.value().copied(),
                );
                let mut out = None;
                for row in 0..log_n as usize {
                    let log_n = log_n - row as u32;
                    config.fold[log_n as usize - 1].enable(&mut region, row)?;
                    values = (0..values.len() / 2)
                        .map(|j| {
                            let k = subgroup_point(log_n, 2 * j).invert().unwrap() * F::TWO_INV;
                            let (a, b) = (values[2 * j], values[2 * j + 1]);
                            (a + b).map(|s| s * E::from(F::TWO_INV))
                                + ((beta * (a - b)).zip(x_inv)).map(|(p, x)| p * E::from(x * k))
                        })
                        .collect();
                    (beta, x_inv, x) = (beta * beta, x_inv * x_inv, x * x);
                    let mut assign = |v: Value<F>, col: usize| {
                        let cell =
                            region.assign_advice(|| "fold", config.advice[col], row + 1, || v)?;
                        Ok::<_, Error>(AssignedNative::from_cell(cell))
                    };
                    let mut cells = vec![];
                    for (j, v) in values.iter().enumerate() {
                        for i in 0..2 {
                            cells.push(assign(v.map(|v| coord(v, i)), 2 * j + i)?);
                        }
                    }
                    for i in 0..2 {
                        assign(beta.map(|b| coord(b, i)), FOLD_BETA + i)?;
                    }
                    assign(x_inv, FOLD_FIRST_INV)?;
                    out = Some((AssignedExt(cells), assign(x, FOLD_FIRST)?));
                }
                Ok(out.expect("at least two values"))
            },
        )
    }

    /// `Π_k (a - b_k)` over the points `b_k` of `points`, where `one` is a cell
    /// constrained to one and `pad` to `a - 1`.
    pub fn product_of_differences(
        &self,
        layouter: &mut impl Layouter<F>,
        (one, pad): (&AssignedNative<F>, &AssignedNative<F>),
        a: &AssignedNative<F>,
        points: &[AssignedNative<F>],
    ) -> Result<AssignedNative<F>, Error> {
        let config = &self.config;
        layouter.assign_region(
            || "differences",
            |mut region| {
                let mut product = one.clone();
                for (block, chunk) in points.chunks(DIFFERENCES).enumerate() {
                    let row = 2 * block;
                    config.differences.enable(&mut region, row)?;
                    a.copy_advice(|| "a", &mut region, config.advice[0], row)?;
                    product.copy_advice(|| "p", &mut region, config.advice[1], row)?;
                    let mut value = product.value().copied();
                    for k in 0..DIFFERENCES {
                        let b = chunk.get(k).unwrap_or(pad);
                        b.copy_advice(|| "b", &mut region, config.advice[2 + k], row)?;
                        value = value * a.value().zip(b.value()).map(|(a, b)| *a - b);
                        let cell = region.assign_advice(
                            || "p",
                            config.advice[2 + k],
                            row + 1,
                            || value,
                        )?;
                        product = AssignedNative::from_cell(cell);
                    }
                }
                Ok(product)
            },
        )
    }

    /// Asserts `k (b (x - o) - g) = 0`.
    pub fn assert_interpolation(
        &self,
        layouter: &mut impl Layouter<F>,
        (k, x): (&AssignedNative<F>, &AssignedNative<F>),
        b: &AssignedExt<F>,
        o: &AssignedExt<F>,
        g: &AssignedExt<F>,
    ) -> Result<(), Error> {
        let config = &self.config;
        layouter.assign_region(
            || "interpolation",
            |mut region| {
                config.interpolation.enable(&mut region, 0)?;
                let cells = [k, x].into_iter().chain([b, o, g].into_iter().flat_map(|e| &e.0));
                for (col, cell) in cells.enumerate() {
                    cell.copy_advice(|| "input", &mut region, config.advice[col], 0)?;
                }
                Ok(())
            },
        )
    }

    /// Asserts that `a (b - c) = 0` for every triple `(a, b, c)` of `triples`.
    #[allow(clippy::type_complexity)]
    pub fn assert_zero_products(
        &self,
        layouter: &mut impl Layouter<F>,
        triples: &[(AssignedNative<F>, AssignedNative<F>, AssignedNative<F>)],
    ) -> Result<(), Error> {
        let config = &self.config;
        layouter.assign_region(
            || "zero products",
            |mut region| {
                for (row, chunk) in triples.chunks(ZERO_PRODUCTS).enumerate() {
                    config.zero_products.enable(&mut region, row)?;
                    for (k, (a, b, c)) in chunk.iter().enumerate() {
                        for (i, cell) in [a, b, c].into_iter().enumerate() {
                            cell.copy_advice(
                                || "input",
                                &mut region,
                                config.advice[3 * k + i],
                                row,
                            )?;
                        }
                    }
                    for col in 3 * chunk.len()..3 * ZERO_PRODUCTS {
                        region.assign_advice(
                            || "pad",
                            config.advice[col],
                            row,
                            || Value::known(F::ZERO),
                        )?;
                    }
                }
                Ok(())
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
