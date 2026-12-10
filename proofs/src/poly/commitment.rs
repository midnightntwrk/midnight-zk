//! Trait for a commitment scheme
use std::{
    borrow::Borrow,
    fmt::Debug,
    hash::Hash,
    io::{self, Read},
    ops::Range,
};

use midnight_curves::ff_ext::WithExtension;

use crate::{
    poly::{
        Coeff, Error, EvaluationDomain, ExtendedLagrangeCoeff, Polynomial,
        PolynomialRepresentation, ProverQuery, VerifierQuery, query::PolynomialLabel,
    },
    transcript::{Hashable, Sampleable, Transcript, TranscriptField},
    utils::helpers::{ProcessedSerdeObject, SerdeFormat},
};

/// Public interface for a Polynomial Commitment Scheme (PCS) for polynomials
/// over `F`, opened at points of `F::Ext`.
pub trait PolynomialCommitmentScheme<F: WithExtension>: Clone + Debug {
    /// Parameters needed to generate a proof in the PCS
    type Parameters: Send + Sync;

    /// Parameters needed to verify a proof in the PCS
    type VerifierParameters;

    /// Type of a committed polynomial
    type Commitment: Clone + Debug + Default + PartialEq + ProcessedSerdeObject + Send + Sync;

    /// Verification guard. Allows for batch verification
    type VerificationGuard: Guard<Self::VerifierParameters>;

    /// Generates the parameters of the polynomial commitment scheme, for
    /// committing to polynomials of degree strictly less than `2^k`.
    fn gen_params(k: u32) -> Self::Parameters;

    /// Returns the largest `k` such that `params` can commit to polynomials of
    /// degree strictly less than `2^k`.
    fn max_k(params: &Self::Parameters) -> u32;

    /// Extract the `VerifierParameters` from `Parameters`
    fn get_verifier_params(params: &Self::Parameters) -> Self::VerifierParameters;

    /// Commit to several polynomials, tagging the result with the
    /// corresponding labels for identification during multi-open accumulation.
    ///
    /// The polynomials are committed to in the order given, which must be the
    /// order in which [`read_commitment`](Self::read_commitment) and
    /// [`deserialize_commitment`](Self::deserialize_commitment) receive their
    /// labels.
    ///
    /// Committing to no polynomials does not fail: it returns an empty
    /// commitment, which [`write_commitment`](Self::write_commitment) does not
    /// write to the transcript. An empty commitment holds no polynomial, so it
    /// cannot be queried: the multi-open rejects any query against it.
    ///
    /// # Panics
    ///
    /// Panics if `polynomials` and `labels` have different lengths, or if a
    /// label is repeated.
    fn commit_many<B: PolynomialRepresentation>(
        params: &Self::Parameters,
        polynomials: &[&Polynomial<F, B>],
        labels: &[PolynomialLabel],
    ) -> Self::Commitment;

    /// The evaluations on the extended coset of `domain` of the polynomials
    /// `polynomials[range]`, if the scheme kept them when
    /// [`commit_many`](Self::commit_many) committed to `polynomials` as one
    /// group.
    fn extended_evaluations(
        _domain: &EvaluationDomain<F>,
        _polynomials: &[Polynomial<F, Coeff>],
        _range: Range<usize>,
    ) -> Option<Vec<Polynomial<F, ExtendedLagrangeCoeff>>> {
        None
    }

    /// Commit to a single polynomial in coefficient form, tagging the result
    /// with `label`. Convenience wrapper around
    /// [`commit_many`](Self::commit_many).
    fn commit<B: PolynomialRepresentation>(
        params: &Self::Parameters,
        polynomial: &Polynomial<F, B>,
        label: PolynomialLabel,
    ) -> Self::Commitment {
        Self::commit_many(params, &[polynomial], &[label])
    }

    /// Read a commitment to `labels.len()` polynomials from the proof
    /// transcript, absorbing it into the transcript state and tagging each
    /// polynomial with its label.
    ///
    /// The labels are matched to the points read in the order given, that of
    /// [`commit_many`](Self::commit_many).
    ///
    /// Use [`deserialize_commitment`](Self::deserialize_commitment) instead for
    /// commitments that are not part of the proof.
    ///
    /// # Panics
    ///
    /// Panics if a label is repeated. Labels name the polynomials the
    /// verifying key expects, so a repeat is a caller bug, not a malformed
    /// proof.
    fn read_commitment<T>(
        transcript: &mut T,
        labels: &[PolynomialLabel],
    ) -> io::Result<Self::Commitment>
    where
        Self::Commitment: Hashable<T::Hash>,
        T: Transcript;

    /// Write a commitment produced by [`commit_many`](Self::commit_many) to the
    /// proof transcript, absorbing it in exactly the granularity in which
    /// [`read_commitment`](Self::read_commitment) reads it back.
    ///
    /// A commitment to no polynomials writes and absorbs nothing, and
    /// [`read_commitment`](Self::read_commitment) with no labels reads nothing.
    fn write_commitment<T>(transcript: &mut T, commitment: &Self::Commitment) -> io::Result<()>
    where
        Self::Commitment: Hashable<T::Hash>,
        T: Transcript,
    {
        transcript.write(commitment)
    }

    /// Deserialize a commitment to `labels.len()` polynomials from `reader`,
    /// tagging each polynomial with its label.
    ///
    /// Unlike [`read_commitment`](Self::read_commitment), the bytes come from a
    /// plain reader, typically a serialized verifying key, and nothing is
    /// absorbed into a transcript.
    ///
    /// # Panics
    ///
    /// Panics if a label is repeated.
    fn deserialize_commitment<R: Read>(
        reader: &mut R,
        format: SerdeFormat,
        labels: &[PolynomialLabel],
    ) -> io::Result<Self::Commitment>;

    /// Squeeze the evaluation point used by the protocol to open committed
    /// polynomials. The default implementation simply squeezes a challenge,
    /// but specific PCS may require squeezing challenges satisfying certain
    /// properties, for example fflonk requires the evaluation point to be a
    /// `t`-th power in the field.
    ///
    /// The protocol must squeeze evaluation points through this method.
    fn squeeze_evaluation_point<T>(transcript: &mut T) -> F::Ext
    where
        F::Ext: Sampleable<T::Hash>,
        T: Transcript,
    {
        transcript.squeeze_challenge()
    }

    /// Create a multi-opening proof at a set of [ProverQuery]'s.
    ///
    /// The evaluations of the queries are already in the transcript.
    fn multi_open<T>(
        params: &Self::Parameters,
        prover_query: &[ProverQuery<F>],
        transcript: &mut T,
    ) -> Result<(), Error>
    where
        F: TranscriptField<T::Hash> + Hash + Ord,
        F::Ext: TranscriptField<T::Hash>,
        Self::Commitment: Hashable<T::Hash>,
        T: Transcript;

    /// The labels `commitment` tags its polynomials with.
    fn commitment_labels(commitment: &Self::Commitment) -> Vec<PolynomialLabel>;

    /// Total byte length when committing to `n` polynomials, which is 0 when
    /// `n` is 0.
    ///
    /// For schemes that commit each polynomial independently (e.g. KZG), this
    /// equals `n` times the per-commitment size. Override for schemes that fold
    /// `n` polynomials into a single proof element (e.g. fflonk).
    fn commitment_byte_length(n: usize) -> usize {
        n * Self::Commitment::default().byte_length(SerdeFormat::Processed)
    }

    /// Verify an multi-opening proof for a given set of [VerifierQuery]'s, on
    /// polynomials of degree strictly less than `2^k`.
    /// The function fails if the transcript has trailing bytes.
    fn multi_prepare<'com, T>(
        k: u32,
        verifier_query: &[VerifierQuery<'com, F, Self>],
        transcript: &mut T,
    ) -> Result<Self::VerificationGuard, Error>
    where
        F: TranscriptField<T::Hash> + Hash + Ord,
        F::Ext: TranscriptField<T::Hash>,
        Self::Commitment: Hashable<T::Hash> + 'com,
        T: Transcript;
}

/// A [`PolynomialCommitmentScheme`] that commits to polynomials interleaved
/// in chunks of up to `2^LOG2_T_MAX` polynomials.
pub trait InterleavedCommit<F: WithExtension, const LOG2_T_MAX: u32>:
    PolynomialCommitmentScheme<F>
{
    /// The parameters for committing interleaved: the parameters of the
    /// scheme, with whatever committing interleaved precomputes from them.
    /// Building them from the parameters of the scheme can be costly: see the
    /// docs of the implementation.
    type Parameters: From<<Self as PolynomialCommitmentScheme<F>>::Parameters>
        + Borrow<<Self as PolynomialCommitmentScheme<F>>::Parameters>
        + Send
        + Sync;

    /// Commit to `g(X) = Σ_i X^i f_i(X^t)` for every chunk `f_0, ..., f_{k-1}`
    /// of `chunks`, with `t` the next power of two of `k`, tagging the `g` of
    /// each chunk with the corresponding label.
    ///
    /// # Panics
    ///
    /// Panics if `chunks` and `labels` have different lengths, if a label is
    /// repeated, or if the polynomials of a chunk have different lengths.
    fn commit_interleaved<B: PolynomialRepresentation>(
        params: &<Self as InterleavedCommit<F, LOG2_T_MAX>>::Parameters,
        chunks: &[&[&Polynomial<F, B>]],
        labels: &[PolynomialLabel],
    ) -> Self::Commitment;
}

/// Interface for verifier finalizer, given the verifier parameters `VP` of
/// its PCS
pub trait Guard<VP>: Sized {
    /// Finalize the verification guard
    fn verify(self, params: &VP) -> Result<(), Error>;

    /// Finalize a batch of verification guards
    fn batch_verify<'a, I, J>(guards: I, params: J) -> Result<(), Error>
    where
        I: ExactSizeIterator<Item = Self>,
        J: ExactSizeIterator<Item = &'a VP>,
        VP: 'a,
    {
        assert_eq!(guards.len(), params.len());
        guards
            .into_iter()
            .zip(params)
            .try_for_each(|(guard, params)| guard.verify(params))
    }
}
