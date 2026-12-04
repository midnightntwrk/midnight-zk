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

use std::{
    hash::Hash,
    io::{self, Read},
};

use midnight_curves::ff_ext::WithExtension;

use crate::{
    poly::{
        Error, Polynomial, PolynomialRepresentation, ProverQuery, VerifierQuery,
        commitment::{Guard, PolynomialCommitmentScheme},
        query::PolynomialLabel,
    },
    transcript::{Hashable, Transcript, TranscriptField, TranscriptHash},
    utils::helpers::{ProcessedSerdeObject, SerdeFormat},
};

/// The [dummy scheme](self). Its parameters are the `k` they were generated
/// for, and its verifier takes no parameters.
#[derive(Clone, Debug)]
pub struct DummyPCS;

/// The verification guard of the [dummy scheme](self), which always passes.
#[derive(Debug)]
pub struct DummyGuard;

impl Guard<()> for DummyGuard {
    fn verify(self, _params: &()) -> Result<(), Error> {
        Ok(())
    }
}

impl<F: WithExtension> PolynomialCommitmentScheme<F> for DummyPCS {
    type Parameters = u32;
    type VerifierParameters = ();
    type Commitment = DummyCommitment;
    type VerificationGuard = DummyGuard;

    fn gen_params(k: u32) -> u32 {
        k
    }

    fn max_k(params: &u32) -> u32 {
        *params
    }

    fn get_verifier_params(_params: &u32) {}

    fn commit_many<B: PolynomialRepresentation>(
        _params: &u32,
        polynomials: &[&Polynomial<F, B>],
        labels: &[PolynomialLabel],
    ) -> DummyCommitment {
        assert_eq!(
            polynomials.len(),
            labels.len(),
            "polynomials and labels must have the same length"
        );
        PolynomialLabel::assert_distinct(labels);
        DummyCommitment(labels.to_vec())
    }

    fn read_commitment<T>(
        _transcript: &mut T,
        labels: &[PolynomialLabel],
    ) -> io::Result<DummyCommitment>
    where
        DummyCommitment: Hashable<T::Hash>,
        T: Transcript,
    {
        PolynomialLabel::assert_distinct(labels);
        Ok(DummyCommitment(labels.to_vec()))
    }

    fn write_commitment<T>(_transcript: &mut T, _commitment: &DummyCommitment) -> io::Result<()>
    where
        DummyCommitment: Hashable<T::Hash>,
        T: Transcript,
    {
        Ok(())
    }

    fn deserialize_commitment<R: Read>(
        _reader: &mut R,
        _format: SerdeFormat,
        labels: &[PolynomialLabel],
    ) -> io::Result<DummyCommitment> {
        PolynomialLabel::assert_distinct(labels);
        Ok(DummyCommitment(labels.to_vec()))
    }

    fn multi_open<T>(
        _params: &u32,
        _queries: &[ProverQuery<F>],
        _transcript: &mut T,
    ) -> Result<(), Error>
    where
        F: TranscriptField<T::Hash> + Hash + Ord,
        DummyCommitment: Hashable<T::Hash>,
        T: Transcript,
    {
        Ok(())
    }

    fn commitment_labels(commitment: &DummyCommitment) -> Vec<PolynomialLabel> {
        commitment.0.clone()
    }

    fn multi_prepare<'com, T>(
        _k: u32,
        _queries: &[VerifierQuery<'com, F, Self>],
        transcript: &mut T,
    ) -> Result<DummyGuard, Error>
    where
        F: TranscriptField<T::Hash> + Hash + Ord,
        DummyCommitment: Hashable<T::Hash> + 'com,
        T: Transcript,
    {
        transcript.assert_empty().map_err(|_| Error::OpeningError)?;
        Ok(DummyGuard)
    }
}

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
