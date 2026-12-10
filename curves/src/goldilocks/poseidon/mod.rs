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
//! The off-circuit permutation is ported from Plonky2
//! (<https://github.com/0xPolygonZero/plonky2>), Copyright (c) 2022 The Plonky2
//! Authors, licensed under MIT or Apache-2.0: the partial rounds use sparse
//! matrices, and the MDS matrix is applied in the frequency domain (adapted
//! there from Winterfell).

#[cfg(target_arch = "x86_64")]
mod avx512;
mod constants;

use core::ops::{Add, Mul, Neg, Sub};

use constants::{
    FAST_PARTIAL_FIRST_ROUND_CONSTANT, FAST_PARTIAL_ROUND_CONSTANTS,
    FAST_PARTIAL_ROUND_INITIAL_MATRIX, FAST_PARTIAL_ROUND_VS, FAST_PARTIAL_ROUND_W_HATS,
    ROUND_CONSTANTS,
};
use ff::Field;

use super::Goldilocks as F;

/// The number of elements of the state.
pub const WIDTH: usize = 12;

/// The number of full rounds before, and after, the partial rounds.
pub const HALF_FULL_ROUNDS: usize = 4;

/// The number of partial rounds.
pub const PARTIAL_ROUNDS: usize = 22;

/// The first row of the circulant MDS matrix, to which `MDS_DIAG_0` is added
/// on the diagonal entry of the first row.
const MDS_CIRC: [u64; WIDTH] = [17, 15, 41, 16, 2, 28, 13, 13, 39, 18, 34, 20];
const MDS_DIAG_0: u64 = 8;

/// The entry `(r, i)` of the MDS matrix.
pub fn mds(r: usize, i: usize) -> F {
    let diag = if r == 0 && i == 0 { MDS_DIAG_0 } else { 0 };
    F::from(MDS_CIRC[(i + WIDTH - r) % WIDTH] + diag)
}

/// The constants added to the state at round `round`.
pub fn round_constants(round: usize) -> [F; WIDTH] {
    ROUND_CONSTANTS[round].map(F::from)
}

/// The S-box.
pub fn sbox(x: F) -> F {
    let x3 = x.square() * x;
    x3.square() * x
}

/// The product of the MDS matrix and `state`: the circulant part applies to
/// the low and high halves of the elements in the frequency domain, without
/// overflow, and the result is reduced once.
#[inline(always)]
fn mds_layer(state: &[F; WIDTH]) -> [F; WIDTH] {
    let low = mds_multiply_freq(state.map(|x| x.0 as u32 as i64)).map(|x| x as u64);
    let high = mds_multiply_freq(state.map(|x| (x.0 >> 32) as i64)).map(|x| x as u64);
    let mut result: [F; WIDTH] = core::array::from_fn(|r| {
        let s = low[r] as u128 + ((high[r] as u128) << 32);
        F::reduce96(s as u64, (s >> 64) as u32)
    });
    let s = MDS_DIAG_0 as u128 * state[0].0 as u128;
    result[0] += F::reduce96(s as u64, (s >> 64) as u32);
    result
}

/// The rounds of indices `rounds`, all of them full.
#[inline(always)]
fn full_rounds(state: &mut [F; WIDTH], rounds: core::ops::Range<usize>) {
    for round in rounds {
        state.iter_mut().zip(&ROUND_CONSTANTS[round]).for_each(|(x, c)| *x += F(*c));
        state.iter_mut().for_each(|x| *x = sbox(*x));
        *state = mds_layer(state);
    }
}

/// The partial rounds, as a dense matrix followed by sparse ones: every round
/// matrix is `[[m_00, v], [ŵ, Id]]` up to a change of basis, passing the
/// S-box input of round `i` to `sbox_input(i, _)`.
#[inline(always)]
fn partial_rounds(state: &mut [F; WIDTH], mut sbox_input: impl FnMut(usize, F)) {
    state
        .iter_mut()
        .zip(&FAST_PARTIAL_FIRST_ROUND_CONSTANT)
        .for_each(|(x, c)| *x += F(*c));
    let mut init = [F::ZERO; WIDTH];
    init[0] = state[0];
    for (r, row) in FAST_PARTIAL_ROUND_INITIAL_MATRIX.iter().enumerate() {
        for (c, t) in row.iter().enumerate() {
            init[c + 1] += state[r + 1] * F(*t);
        }
    }
    *state = init;
    for (i, c) in FAST_PARTIAL_ROUND_CONSTANTS.iter().enumerate() {
        sbox_input(i, state[0]);
        state[0] = sbox(state[0]) + F(*c);
        // `m_00 s_0 + ŵ · s_{1..}`, over 160 bits.
        let (mut lo, mut hi) = (
            (MDS_CIRC[0] + MDS_DIAG_0) as u128 * state[0].0 as u128,
            0u32,
        );
        for (j, w) in FAST_PARTIAL_ROUND_W_HATS[i].iter().enumerate() {
            let carry;
            (lo, carry) = lo.overflowing_add(*w as u128 * state[j + 1].0 as u128);
            hi += carry as u32;
        }
        let s0 = state[0];
        let lo_hi = F::reduce96((lo >> 64) as u64, hi).0;
        state[0] = F::reduce128(((lo_hi as u128) << 64) + (lo as u64 as u128));
        for (j, v) in FAST_PARTIAL_ROUND_VS[i].iter().enumerate() {
            state[j + 1] = F::reduce128(state[j + 1].0 as u128 + s0.0 as u128 * *v as u128);
        }
    }
}

/// The Poseidon permutation.
pub fn permutation(mut state: [F; WIDTH]) -> [F; WIDTH] {
    full_rounds(&mut state, 0..HALF_FULL_ROUNDS);
    partial_rounds(&mut state, |_, _| {});
    full_rounds(
        &mut state,
        HALF_FULL_ROUNDS + PARTIAL_ROUNDS..2 * HALF_FULL_ROUNDS + PARTIAL_ROUNDS,
    );
    state
}

/// The intermediate values of the permutation of a state.
pub struct Trace {
    /// The state after each full round.
    pub full_rounds: [[F; WIDTH]; 2 * HALF_FULL_ROUNDS],
    /// The S-box input of each partial round.
    pub sbox_inputs: [F; PARTIAL_ROUNDS],
    /// The state after the partial rounds.
    pub partial_rounds: [F; WIDTH],
}

/// The intermediate values of the permutation of `state`.
pub fn trace(mut state: [F; WIDTH]) -> Trace {
    let mut sbox_inputs = [F::ZERO; PARTIAL_ROUNDS];
    let mut full = [[F::ZERO; WIDTH]; 2 * HALF_FULL_ROUNDS];
    for (r, round) in full[..HALF_FULL_ROUNDS].iter_mut().enumerate() {
        full_rounds(&mut state, r..r + 1);
        *round = state;
    }
    partial_rounds(&mut state, |i, x| sbox_inputs[i] = x);
    let partial = state;
    for (r, round) in full[HALF_FULL_ROUNDS..].iter_mut().enumerate() {
        let r = HALF_FULL_ROUNDS + PARTIAL_ROUNDS + r;
        full_rounds(&mut state, r..r + 1);
        *round = state;
    }
    Trace {
        full_rounds: full,
        sbox_inputs,
        partial_rounds: partial,
    }
}

/// The permutation of every state of `states`, 8 of them at once with
/// AVX-512 when the CPU supports it.
pub fn permutations(states: &mut [[F; WIDTH]]) {
    #[cfg(target_arch = "x86_64")]
    if std::is_x86_feature_detected!("avx512f") {
        let mut chunks = states.chunks_exact_mut(8);
        // SAFETY: the CPU supports AVX-512.
        (&mut chunks).for_each(|chunk| unsafe { avx512::permutation_x8(chunk) });
        chunks.into_remainder().iter_mut().for_each(|s| *s = permutation(*s));
        return;
    }
    states.iter_mut().for_each(|s| *s = permutation(*s));
}

/// The circulant part of the MDS matrix times `state`, for elements below
/// `2^32`, through 4-point FFTs (Plonky2, adapted from Winterfell's
/// `mds_f64_12x12.rs`). The output is not reduced.
#[inline(always)]
fn mds_multiply_freq<T: Lane>(state: [T; 12]) -> [T; 12] {
    const BLOCK_ONE: [i64; 3] = [16, 32, 16];
    const BLOCK_TWO: [(i64, i64); 3] = [(2, -1), (-4, 1), (16, 1)];
    const BLOCK_THREE: [i64; 3] = [-1, -8, 2];
    let [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] = state;
    let (u0, u1, u2) = fft4_real([s0, s3, s6, s9]);
    let (u4, u5, u6) = fft4_real([s1, s4, s7, s10]);
    let (u8, u9, u10) = fft4_real([s2, s5, s8, s11]);
    let [v0, v4, v8] = block1([u0, u4, u8], BLOCK_ONE);
    let [v1, v5, v9] = block2([u1, u5, u9], BLOCK_TWO);
    let [v2, v6, v10] = block3([u2, u6, u10], BLOCK_THREE);
    let [s0, s3, s6, s9] = ifft4_real_unreduced((v0, v1, v2));
    let [s1, s4, s7, s10] = ifft4_real_unreduced((v4, v5, v6));
    let [s2, s5, s8, s11] = ifft4_real_unreduced((v8, v9, v10));
    [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
}

#[inline(always)]
fn block1<T: Lane>(x: [T; 3], y: [i64; 3]) -> [T; 3] {
    let [x0, x1, x2] = x;
    let [y0, y1, y2] = y;
    [
        x0 * y0 + x1 * y2 + x2 * y1,
        x0 * y1 + x1 * y0 + x2 * y2,
        x0 * y2 + x1 * y1 + x2 * y0,
    ]
}

/// Products of complex numbers, with Karatsuba.
#[inline(always)]
fn block2<T: Lane>(x: [(T, T); 3], y: [(i64, i64); 3]) -> [(T, T); 3] {
    let [(x0r, x0i), (x1r, x1i), (x2r, x2i)] = x;
    let [(y0r, y0i), (y1r, y1i), (y2r, y2i)] = y;
    let (x0s, x1s, x2s) = (x0r + x0i, x1r + x1i, x2r + x2i);
    let (y0s, y1s, y2s) = (y0r + y0i, y1r + y1i, y2r + y2i);

    // x0 y0 - i x1 y2 - i x2 y1
    let m0 = (x0r * y0r, x0i * y0i);
    let m1 = (x1r * y2r, x1i * y2i);
    let m2 = (x2r * y1r, x2i * y1i);
    let z0r = (m0.0 - m0.1) + (x1s * y2s - m1.0 - m1.1) + (x2s * y1s - m2.0 - m2.1);
    let z0i = (x0s * y0s - m0.0 - m0.1) + (-m1.0 + m1.1) + (-m2.0 + m2.1);

    // x0 y1 + x1 y0 - i x2 y2
    let m0 = (x0r * y1r, x0i * y1i);
    let m1 = (x1r * y0r, x1i * y0i);
    let m2 = (x2r * y2r, x2i * y2i);
    let z1r = (m0.0 - m0.1) + (m1.0 - m1.1) + (x2s * y2s - m2.0 - m2.1);
    let z1i = (x0s * y1s - m0.0 - m0.1) + (x1s * y0s - m1.0 - m1.1) + (-m2.0 + m2.1);

    // x0 y2 + x1 y1 + x2 y0
    let m0 = (x0r * y2r, x0i * y2i);
    let m1 = (x1r * y1r, x1i * y1i);
    let m2 = (x2r * y0r, x2i * y0i);
    let z2r = (m0.0 - m0.1) + (m1.0 - m1.1) + (m2.0 - m2.1);
    let z2i = (x0s * y2s - m0.0 - m0.1) + (x1s * y1s - m1.0 - m1.1) + (x2s * y0s - m2.0 - m2.1);

    [(z0r, z0i), (z1r, z1i), (z2r, z2i)]
}

#[inline(always)]
fn block3<T: Lane>(x: [T; 3], y: [i64; 3]) -> [T; 3] {
    let [x0, x1, x2] = x;
    let [y0, y1, y2] = y;
    [
        x0 * y0 - x1 * y2 - x2 * y1,
        x0 * y1 + x1 * y0 - x2 * y2,
        x0 * y2 + x1 * y1 + x2 * y0,
    ]
}

/// Real 4-point FFT over integers.
#[inline(always)]
fn fft4_real<T: Lane>(x: [T; 4]) -> (T, (T, T), T) {
    let (z0, z2) = (x[0] + x[2], x[0] - x[2]);
    let (z1, z3) = (x[1] + x[3], x[1] - x[3]);
    (z0 + z1, (z2, -z3), z0 - z1)
}

/// Real 4-point inverse FFT over integers, without the division by 4.
#[inline(always)]
fn ifft4_real_unreduced<T: Lane>(y: (T, (T, T), T)) -> [T; 4] {
    let (z0, z1, z2, z3) = (y.0 + y.2, y.0 - y.2, y.1.0, -y.1.1);
    [z0 + z2, z1 + z3, z0 - z2, z1 - z3]
}

/// Integers, or vectors of them, in the 4-point FFTs of the MDS matrix.
trait Lane:
    Copy + Add<Output = Self> + Sub<Output = Self> + Neg<Output = Self> + Mul<i64, Output = Self>
{
}

impl Lane for i64 {}

#[cfg(test)]
mod tests {
    use super::*;

    /// The fast permutation equals the plain one, round by round.
    #[test]
    fn test_fast_rounds() {
        let plain = |mut state: [F; WIDTH]| {
            for round in 0..2 * HALF_FULL_ROUNDS + PARTIAL_ROUNDS {
                state.iter_mut().zip(round_constants(round)).for_each(|(x, c)| *x += c);
                match (HALF_FULL_ROUNDS..HALF_FULL_ROUNDS + PARTIAL_ROUNDS).contains(&round) {
                    true => state[0] = sbox(state[0]),
                    false => state.iter_mut().for_each(|x| *x = sbox(*x)),
                }
                state = core::array::from_fn(|r| (0..WIDTH).map(|i| mds(r, i) * state[i]).sum());
            }
            state
        };
        let mut rng = rand_core::OsRng;
        for _ in 0..1000 {
            let input = core::array::from_fn(|_| F::random(&mut rng));
            assert_eq!(permutation(input), plain(input));
        }
        // Non-canonical representatives of large elements.
        let input = core::array::from_fn(|i| F(u64::MAX - i as u64));
        assert_eq!(permutation(input), plain(input));
    }

    /// The batched permutations equal the permutation of every state.
    #[test]
    fn test_permutations() {
        let mut rng = rand_core::OsRng;
        let mut states: Vec<[F; WIDTH]> =
            (0..1000).map(|_| core::array::from_fn(|_| F::random(&mut rng))).collect();
        // Non-reduced elements.
        states[0] = [F(u64::MAX); WIDTH];
        states[1] = [F(u64::MAX - 1); WIDTH];
        let expected: Vec<_> = states.iter().map(|s| permutation(*s)).collect();
        permutations(&mut states);
        assert_eq!(states, expected);
    }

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
}
