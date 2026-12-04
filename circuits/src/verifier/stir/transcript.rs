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

//! The in-circuit counterpart of the
//! [`PoseidonGoldilocks`](midnight_proofs::transcript::PoseidonGoldilocks)
//! transcript.

use midnight_curves::goldilocks::Goldilocks as F;
use midnight_proofs::{
    circuit::{Layouter, Value},
    plonk::Error,
    transcript::{CircuitTranscript, Hashable, PoseidonGoldilocks as P, Transcript},
};

use crate::{
    field::NativeGadget,
    hash::poseidon_goldilocks::{PoseidonGoldilocksChip, PoseidonGoldilocksSponge},
    verifier::transcript_gadget::{InCircuitHashable, InCircuitSampleable, InCircuitTranscript},
};

/// An in-circuit transcript over a witnessed proof, with the Poseidon sponge
/// over Goldilocks.
#[derive(Clone, Debug)]
pub struct PoseidonGoldilocksTranscriptGadget {
    chip: PoseidonGoldilocksChip,
    native: NativeGadget<F>,
    sponge: Option<PoseidonGoldilocksSponge>,
    reader: Option<CircuitTranscript<P>>,
}

impl PoseidonGoldilocksTranscriptGadget {
    /// The transcript hashing with `chip`.
    pub fn new(chip: &PoseidonGoldilocksChip, native: &NativeGadget<F>) -> Self {
        PoseidonGoldilocksTranscriptGadget {
            chip: chip.clone(),
            native: native.clone(),
            sponge: None,
            reader: None,
        }
    }

    fn sponge(&mut self) -> &mut PoseidonGoldilocksSponge {
        self.sponge.as_mut().expect("You must init the transcript gadget")
    }

    fn reader(&mut self) -> &mut CircuitTranscript<P> {
        self.reader.as_mut().expect("You must init the transcript gadget")
    }
}

impl InCircuitTranscript<F> for PoseidonGoldilocksTranscriptGadget {
    type Hash = P;

    fn init_with_proof(
        &mut self,
        layouter: &mut impl Layouter<F>,
        proof: Value<Vec<u8>>,
    ) -> Result<(), Error> {
        let mut bytes = vec![];
        proof.map(|p| bytes = p);
        self.sponge = Some(PoseidonGoldilocksSponge::new(
            layouter,
            &self.chip,
            &self.native,
        )?);
        self.reader = Some(CircuitTranscript::init_from_bytes(&bytes));
        Ok(())
    }

    fn squeeze_challenge<V: InCircuitSampleable<F>>(
        &mut self,
        layouter: &mut impl Layouter<F>,
    ) -> Result<V, Error> {
        Ok(V::sample(&self.sponge().squeeze(layouter)?))
    }

    fn common<V>(
        &mut self,
        layouter: &mut impl Layouter<F>,
        chip: &V::Chip,
        value: &V,
    ) -> Result<(), Error>
    where
        V::Element: Hashable<P>,
        V: InCircuitHashable<F>,
    {
        let inputs = value.to_input(layouter, chip)?;
        self.sponge().absorb(&inputs);
        Ok(())
    }

    fn read<V>(
        &mut self,
        layouter: &mut impl Layouter<F>,
        chip: &V::Chip,
        shape: &V::Shape,
    ) -> Result<V, Error>
    where
        V::Element: Hashable<P>,
        V: InCircuitHashable<F>,
    {
        let read = self.reader().read().ok();
        let value = V::assign_read(layouter, chip, shape, read)?;
        self.common(layouter, chip, &value)?;
        Ok(value)
    }

    fn read_unabsorbed<V: Hashable<P>>(&mut self) -> Option<V> {
        self.reader().read_unabsorbed().ok()
    }
}
