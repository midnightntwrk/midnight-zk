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

//! The in-circuit transcript of the [STIR verifier](super): a Poseidon sponge,
//! with an off-circuit reader of the proof.

use midnight_curves::goldilocks::{Goldilocks as F, GoldilocksExt2 as E};
use midnight_proofs::{
    circuit::{Layouter, Value},
    plonk::Error,
    poly::fri::merkle::{Digest, elements_digest},
    transcript::{CircuitTranscript, Hashable, PoseidonGoldilocks as P, Transcript},
};

use super::StirChips;
use crate::{
    field::{AssignedExt, AssignedNative},
    hash::poseidon_goldilocks::{AssignedDigest, PoseidonGoldilocksSponge},
    instructions::AssignmentInstructions,
};

/// An in-circuit transcript over a witnessed proof. A value read from the proof
/// is a witness freely chosen by the prover; the reader only parses the proof.
#[derive(Clone, Debug)]
pub struct StirTranscript {
    sponge: PoseidonGoldilocksSponge,
    reader: CircuitTranscript<P>,
}

impl StirTranscript {
    /// The transcript of `proof`.
    pub fn new(
        layouter: &mut impl Layouter<F>,
        chips: &StirChips,
        proof: Value<Vec<u8>>,
    ) -> Result<Self, Error> {
        let mut bytes = vec![];
        proof.map(|p| bytes = p);
        Ok(StirTranscript {
            sponge: PoseidonGoldilocksSponge::new(layouter, &chips.poseidon, &chips.native)?,
            reader: CircuitTranscript::init_from_bytes(&bytes),
        })
    }

    /// Absorbs `values`.
    pub fn absorb(&mut self, values: &[AssignedNative<F>]) {
        self.sponge.absorb(values)
    }

    /// Squeezes an element of the base field.
    pub fn squeeze_base(
        &mut self,
        l: &mut impl Layouter<F>,
        _chips: &StirChips,
    ) -> Result<AssignedNative<F>, Error> {
        let [x, _] = self.sponge.squeeze(l)?;
        Ok(x)
    }

    /// Squeezes an element of the extension.
    pub fn squeeze_ext(
        &mut self,
        l: &mut impl Layouter<F>,
        _chips: &StirChips,
    ) -> Result<AssignedExt<F>, Error> {
        Ok(AssignedExt(self.sponge.squeeze(l)?.to_vec()))
    }

    /// Reads values, the default one if the proof has ended, and absorbs their
    /// coordinates.
    fn read_coords(
        &mut self,
        l: &mut impl Layouter<F>,
        chips: &StirChips,
        coords: Vec<F>,
    ) -> Result<Vec<AssignedNative<F>>, Error> {
        let assigned = chips
            .native
            .assign_many(l, &coords.into_iter().map(Value::known).collect::<Vec<_>>())?;
        self.sponge.absorb(&assigned);
        Ok(assigned)
    }

    /// Reads an element of the base field and absorbs it.
    pub fn read_base(
        &mut self,
        l: &mut impl Layouter<F>,
        chips: &StirChips,
    ) -> Result<AssignedNative<F>, Error> {
        let value = self.reader.read::<F>().unwrap_or_default();
        Ok(self.read_coords(l, chips, vec![value])?.pop().unwrap())
    }

    /// Reads an element of the extension and absorbs it.
    pub fn read_ext(
        &mut self,
        l: &mut impl Layouter<F>,
        chips: &StirChips,
    ) -> Result<AssignedExt<F>, Error> {
        let value = self.reader.read::<E>().unwrap_or_default();
        Ok(AssignedExt(self.read_coords(
            l,
            chips,
            vec![value.c0, value.c1],
        )?))
    }

    /// Reads a Merkle digest and absorbs it.
    pub fn read_digest(
        &mut self,
        l: &mut impl Layouter<F>,
        chips: &StirChips,
    ) -> Result<AssignedDigest, Error> {
        let elements: Vec<F> =
            (0..4).map(|_| self.reader.read::<F>().unwrap_or_default()).collect();
        Ok(self.read_coords(l, chips, elements)?.try_into().unwrap())
    }

    /// Reads a value written without absorbing it, the default one if the proof
    /// has ended.
    pub(super) fn read_unabsorbed<T: Hashable<P> + Default>(&mut self) -> T {
        self.reader.read_unabsorbed().unwrap_or_default()
    }

    /// Reads a Merkle digest written without absorbing it.
    pub(super) fn read_unabsorbed_digest(&mut self) -> Option<Digest> {
        let elements: Vec<F> =
            (0..4).map(|_| self.reader.read_unabsorbed()).collect::<Result<_, _>>().ok()?;
        Some(elements_digest(&elements))
    }
}
