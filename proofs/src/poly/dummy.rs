//! A polynomial commitment scheme that commits to nothing and accepts every
//! opening proof.
//!
//! **This scheme is unsound.** A commitment carries no information about the
//! committed polynomials, so the prover is free to claim any evaluation. It
//! exists to measure the cost of the real schemes, by running the proof
//! system with a PCS that does no work.
//!
//! Commitments are empty: they occupy no bytes in proofs and verifying keys,
//! and are not absorbed into transcripts.

use std::io::{self, Read};

use crate::{
    poly::query::PolynomialLabel,
    transcript::{Hashable, TranscriptHash},
    utils::helpers::{ProcessedSerdeObject, SerdeFormat},
};

/// A commitment of the [dummy scheme](self): the labels of the committed
/// polynomials and nothing else.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct DummyCommitment(pub Vec<PolynomialLabel>);

/// A dummy commitment is serialized as no bytes, so `read` cannot know how many
/// polynomials it holds and is unimplemented: commitments are read through
/// `read_commitment` or `deserialize_commitment`, whose labels supply them.
impl ProcessedSerdeObject for DummyCommitment {
    fn read<R: io::Read>(_reader: &mut R, _format: SerdeFormat) -> io::Result<Self> {
        unimplemented!(
            "use `PolynomialCommitmentScheme::deserialize_commitment` to read a labeled commitment"
        )
    }

    fn write<W: io::Write>(&self, _writer: &mut W, _format: SerdeFormat) -> io::Result<()> {
        Ok(())
    }

    fn byte_length(&self, _format: SerdeFormat) -> usize {
        0
    }
}

impl<H: TranscriptHash> Hashable<H> for DummyCommitment {
    fn to_input(&self) -> H::Input {
        std::iter::empty().collect()
    }

    fn to_bytes(&self) -> Vec<u8> {
        vec![]
    }

    fn read(_buffer: &mut impl Read) -> io::Result<Self> {
        Ok(Self::default())
    }
}
