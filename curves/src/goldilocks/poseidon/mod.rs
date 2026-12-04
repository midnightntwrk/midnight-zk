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

mod constants;

use constants::ROUND_CONSTANTS;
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

/// The product of the MDS matrix and `state`, each row accumulated without
/// reduction, as its entries are small.
fn mds_layer(state: &[F; WIDTH]) -> [F; WIDTH] {
    core::array::from_fn(|r| {
        let row =
            (0..WIDTH).map(|i| (MDS_CIRC[(i + WIDTH - r) % WIDTH] as u128) * state[i].0 as u128);
        let diag = if r == 0 {
            MDS_DIAG_0 as u128 * state[0].0 as u128
        } else {
            0
        };
        F::reduce128(row.sum::<u128>() + diag)
    })
}

/// The Poseidon permutation.
pub fn permutation(mut state: [F; WIDTH]) -> [F; WIDTH] {
    let partial = HALF_FULL_ROUNDS..HALF_FULL_ROUNDS + PARTIAL_ROUNDS;
    for (round, rc) in ROUND_CONSTANTS.iter().enumerate() {
        state.iter_mut().zip(rc).for_each(|(x, c)| *x += F::from_u64_reduced(*c));
        match partial.contains(&round) {
            true => state[0] = sbox(state[0]),
            false => state.iter_mut().for_each(|x| *x = sbox(*x)),
        }
        state = mds_layer(&state);
    }
    state
}

#[cfg(test)]
mod tests {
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
}
