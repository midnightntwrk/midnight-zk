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

//! In-circuit counterparts of the Poseidon sponge over Goldilocks of
//! [`midnight_proofs::transcript::PoseidonGoldilocks`]: its transcript, and its
//! hash of Merkle leaves and nodes.

use ff::Field;
use midnight_curves::goldilocks::Goldilocks as F;
use midnight_proofs::{circuit::Layouter, plonk::Error};

use super::{PoseidonGoldilocksChip, WIDTH};
use crate::{
    field::{AssignedNative, NativeGadget},
    instructions::AssignmentInstructions,
};

/// The number of elements absorbed by a permutation.
pub const RATE: usize = 8;

/// An assigned Merkle digest.
pub type AssignedDigest = [AssignedNative<F>; 4];

/// A sponge whose absorbed elements are queued. A squeeze overwrites the rate
/// with every chunk of the queue followed by a permutation, or just permutes if
/// the queue is empty, and outputs the first two elements of the state.
#[derive(Clone, Debug)]
pub struct PoseidonGoldilocksSponge {
    chip: PoseidonGoldilocksChip,
    state: [AssignedNative<F>; WIDTH],
    queue: Vec<AssignedNative<F>>,
}

impl PoseidonGoldilocksSponge {
    /// A sponge of state zero.
    pub fn new(
        layouter: &mut impl Layouter<F>,
        chip: &PoseidonGoldilocksChip,
        native: &NativeGadget<F>,
    ) -> Result<Self, Error> {
        let zero: AssignedNative<F> = native.assign_fixed(layouter, F::ZERO)?;
        Ok(PoseidonGoldilocksSponge {
            chip: chip.clone(),
            state: core::array::from_fn(|_| zero.clone()),
            queue: vec![],
        })
    }

    /// Queues `inputs`.
    pub fn absorb(&mut self, inputs: &[AssignedNative<F>]) {
        self.queue.extend_from_slice(inputs);
    }

    /// Absorbs the queue and outputs two elements of the state.
    pub fn squeeze(
        &mut self,
        layouter: &mut impl Layouter<F>,
    ) -> Result<[AssignedNative<F>; 2], Error> {
        if self.queue.is_empty() {
            self.state = self.chip.permute(layouter, &self.state)?;
        }
        for chunk in std::mem::take(&mut self.queue).chunks(RATE) {
            self.state[..chunk.len()].clone_from_slice(chunk);
            self.state = self.chip.permute(layouter, &self.state)?;
        }
        Ok([self.state[0].clone(), self.state[1].clone()])
    }
}

impl PoseidonGoldilocksChip {
    /// The digest of a Merkle leaf holding `values`: they are absorbed by
    /// chunks overwriting the rate, from a state whose capacity starts with
    /// a 1.
    pub fn hash_leaf(
        &self,
        layouter: &mut impl Layouter<F>,
        native: &NativeGadget<F>,
        values: &[AssignedNative<F>],
    ) -> Result<AssignedDigest, Error> {
        let zero: AssignedNative<F> = native.assign_fixed(layouter, F::ZERO)?;
        let mut state: [AssignedNative<F>; WIDTH] = core::array::from_fn(|_| zero.clone());
        state[RATE] = native.assign_fixed(layouter, F::ONE)?;
        for chunk in values.chunks(RATE) {
            state[..chunk.len()].clone_from_slice(chunk);
            state = self.permute(layouter, &state)?;
        }
        Ok(core::array::from_fn(|i| state[i].clone()))
    }

    /// The digest of a Merkle node of children `left` and `right`: the
    /// permutation of the children followed by zeros.
    pub fn hash_node(
        &self,
        layouter: &mut impl Layouter<F>,
        native: &NativeGadget<F>,
        left: &AssignedDigest,
        right: &AssignedDigest,
    ) -> Result<AssignedDigest, Error> {
        let zero: AssignedNative<F> = native.assign_fixed(layouter, F::ZERO)?;
        let state: [AssignedNative<F>; WIDTH] = core::array::from_fn(|i| match i {
            0..4 => left[i].clone(),
            4..8 => right[i - 4].clone(),
            _ => zero.clone(),
        });
        let output = self.permute(layouter, &state)?;
        Ok(core::array::from_fn(|i| output[i].clone()))
    }
}

#[cfg(all(test, feature = "hash-based-pcs"))]
mod tests {
    use midnight_proofs::{
        circuit::{SimpleFloorPlanner, Value},
        dev::MockProver,
        plonk::{Advice, Circuit, Column, ConstraintSystem, Fixed},
        poly::fri::merkle::{Digest, MerkleHash, digest_elements},
        transcript::{PoseidonGoldilocks, TranscriptHash},
    };

    use super::*;
    use crate::{
        hash::poseidon_goldilocks::PoseidonGoldilocksConfig, instructions::AssertionInstructions,
        testing_utils::FromScratch,
    };

    type P = PoseidonGoldilocks;

    /// Checks the squeezes of a sponge absorbing `inputs` by chunks, and the
    /// digests of a leaf of `inputs` and of a node, against their off-circuit
    /// values shifted by `offset`.
    #[derive(Clone)]
    struct TestCircuit {
        inputs: Vec<F>,
        offset: F,
    }

    impl Circuit<F> for TestCircuit {
        type Config = (
            <NativeGadget<F> as FromScratch<F>>::Config,
            PoseidonGoldilocksConfig,
        );
        type FloorPlanner = SimpleFloorPlanner;
        type Params = ();

        fn without_witnesses(&self) -> Self {
            self.clone()
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
            let instances = [meta.instance_column(), meta.instance_column()];
            let mut advice: Vec<Column<Advice>> =
                (0..WIDTH).map(|_| meta.advice_column()).collect();
            let mut fixed: Vec<Column<Fixed>> = (0..WIDTH).map(|_| meta.fixed_column()).collect();
            advice.iter().for_each(|c| meta.enable_equality(*c));
            let native =
                NativeGadget::configure_from_scratch(meta, &mut advice, &mut fixed, &instances);
            let poseidon = PoseidonGoldilocksChip::configure(
                meta,
                advice[..WIDTH].try_into().unwrap(),
                fixed[..WIDTH].try_into().unwrap(),
            );
            (native, poseidon)
        }

        fn synthesize(
            &self,
            (native, poseidon): Self::Config,
            mut layouter: impl Layouter<F>,
        ) -> Result<(), Error> {
            let native = NativeGadget::new_from_scratch(&native);
            let chip = PoseidonGoldilocksChip::new(poseidon);
            let l = &mut layouter;
            let inputs = (self.inputs.iter())
                .map(|x| native.assign(l, Value::known(*x)))
                .collect::<Result<Vec<_>, Error>>()?;

            let mut expected = vec![];
            let mut assigned = vec![];
            let mut sponge = PoseidonGoldilocksSponge::new(l, &chip, &native)?;
            let mut off_circuit = P::init();
            for chunk_range in [0..3, 3..3, 3..inputs.len()] {
                sponge.absorb(&inputs[chunk_range.clone()]);
                assigned.extend(sponge.squeeze(l)?);
                off_circuit.absorb(&self.inputs[chunk_range.clone()].to_vec());
                expected.extend(off_circuit.squeeze());
            }

            let leaf = chip.hash_leaf(l, &native, &inputs)?;
            let leaf_digest = <P as MerkleHash<F>>::hash_leaf(&self.inputs);
            let node = chip.hash_node(l, &native, &leaf, &leaf)?;
            let node_digest: Digest = <P as MerkleHash<F>>::hash_node(&leaf_digest, &leaf_digest);
            assigned.extend(leaf.into_iter().chain(node));
            expected.extend(
                digest_elements(&leaf_digest).into_iter().chain(digest_elements(&node_digest)),
            );

            for (a, e) in assigned.iter().zip(expected) {
                native.assert_equal_to_fixed(l, a, e + self.offset)?;
            }
            native.load_from_scratch(l)
        }
    }

    #[test]
    fn test_sponge_and_digests() {
        let inputs: Vec<F> = (0..19).map(|i| F::from(7 * i + 3)).collect();
        let run = |offset| {
            let circuit = TestCircuit {
                inputs: inputs.clone(),
                offset,
            };
            MockProver::run(&circuit, vec![vec![], vec![]]).unwrap().verify().is_ok()
        };
        assert!(run(F::ZERO));
        assert!(!run(F::ONE));
    }
}
