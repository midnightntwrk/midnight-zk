//! This module provides an implementation of a variant of (Turbo)[PLONK][plonk]
//! that is designed specifically for the polynomial commitment scheme described
//! in the [Halo][halo] paper.
//!
//! [halo]: https://eprint.iacr.org/2019/1021
//! [plonk]: https://eprint.iacr.org/2019/953

use blake2b_simd::Params as Blake2bParams;
use midnight_curves::ff_ext::{ExtensionField, WithExtension};

use crate::{
    plonk::permutation::expressions,
    poly::{
        EvaluationDomain, ExtendedLagrangeCoeff, FftDomain, LagrangeCoeff, PinnedEvaluationDomain,
        Polynomial,
    },
    transcript::{HashToField, Hashable, Transcript, TranscriptField, TranscriptHash},
    utils::{
        SerdeFormat,
        helpers::{
            ProcessedSerdeObject, polynomial_slice_byte_length, read_polynomial_vec,
            write_polynomial_slice,
        },
    },
};

mod absorbed_vk;
pub(crate) mod argument;
mod circuit;
mod error;
pub(crate) mod evaluation;
mod keygen;
pub(crate) mod logup;
pub mod permutation;
pub(crate) mod traces;
pub(crate) mod trash;

#[cfg(feature = "bench-internal")]
pub mod bench;

mod prover;
mod verifier;

use std::{collections::BTreeMap, hash::Hash, io};

pub(crate) use absorbed_vk::AbsorbedVk;
pub use circuit::*;
pub use error::*;
pub(crate) use evaluation::Evaluator;
use ff::{Field, WithSmallOrderMulGroup};
pub use keygen::*;
use midnight_curves::serde::SerdeObject;
pub use prover::*;
use rayon::iter::{IntoParallelRefIterator, ParallelIterator};
pub use verifier::*;

use crate::poly::{PolynomialLabel, commitment::PolynomialCommitmentScheme};

/// A field over which proofs are created and verified, with a transcript of
/// hash `H`. Its challenges live in its extension `Self::Ext`.
pub trait ProofField<H: TranscriptHash>:
    TranscriptField<H>
    + WithSmallOrderMulGroup<3>
    + WithExtension<Ext: TranscriptField<H>>
    + HashToField
    + Hash
    + Ord
{
}

impl<H, F> ProofField<H> for F
where
    H: TranscriptHash,
    F: TranscriptField<H>
        + WithSmallOrderMulGroup<3>
        + WithExtension<Ext: TranscriptField<H>>
        + HashToField
        + Hash
        + Ord,
{
}

/// This is a verifying key which allows for the verification of proofs for a
/// particular circuit.
#[derive(Clone, Debug)]
pub struct VerifyingKey<F: WithExtension, PCS: PolynomialCommitmentScheme<F>> {
    domain: EvaluationDomain<F>,
    phase0_commitment: PCS::Commitment,
    cs: ConstraintSystem<F>,
    /// Cached maximum degree of `cs` (which doesn't change after construction).
    cs_degree: usize,
    /// The representative of this `VerifyingKey` in transcripts.
    transcript_repr: F,
}

// Current version of the VK
const VERSION: u8 = 0x03;

impl<F, PCS> VerifyingKey<F, PCS>
where
    F: WithSmallOrderMulGroup<3> + WithExtension + HashToField,
    PCS: PolynomialCommitmentScheme<F>,
{
    /// Writes a verifying key to a buffer, with its curve elements serialized
    /// according to `format` (see [`SerdeFormat`]).
    pub fn write<W: io::Write>(&self, writer: &mut W, format: SerdeFormat) -> io::Result<()> {
        // Version byte that will be checked on read.
        writer.write_all(&[VERSION])?;
        let k = &self.domain.k();
        assert!(*k <= F::S);
        // k value fits in 1 byte
        writer.write_all(&[*k as u8])?;
        self.phase0_commitment.write(writer, format)?;

        Ok(())
    }

    /// Reads a verification key from a buffer for the associated [Circuit].
    ///
    /// Curve elements are parsed according to `format` (see [`SerdeFormat`]).
    /// A key written with `RawBytes` can also be read with
    /// `RawBytesUnchecked`, with which no check on its elements is guaranteed:
    /// only use it on a key from a trusted source.
    pub fn read<R: io::Read, ConcreteCircuit: Circuit<F>>(
        reader: &mut R,
        format: SerdeFormat,
        #[cfg(feature = "circuit-params")] params: ConcreteCircuit::Params,
    ) -> io::Result<Self> {
        let mut cs = ConstraintSystem::default();
        #[cfg(feature = "circuit-params")]
        let _config = ConcreteCircuit::configure_with_params(&mut cs, params);
        #[cfg(not(feature = "circuit-params"))]
        let _config = ConcreteCircuit::configure(&mut cs);

        Self::read_from_cs(reader, format, cs)
    }

    /// Reads a verification key from a buffer, using the provided
    /// [ConstraintSystem].
    ///
    /// Curve elements are parsed according to `format` (see [`SerdeFormat`]).
    pub fn read_from_cs<R: io::Read>(
        reader: &mut R,
        format: SerdeFormat,
        mut cs: ConstraintSystem<F>,
    ) -> io::Result<Self> {
        cs.ext_degree = F::Ext::DEGREE;
        let mut version_byte = [0u8; 1];
        reader.read_exact(&mut version_byte)?;
        if VERSION != version_byte[0] {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "unexpected version byte",
            ));
        }

        let mut k = [0u8; 1];
        reader.read_exact(&mut k)?;
        let k = u8::from_le_bytes(k);
        // Largest k whose extended domain, of size 2^k * (degree - 1), fits in F.
        let max_k = F::S - (cs.degree() as u32 - 1).next_power_of_two().ilog2();
        if k == 0 || k as u32 > max_k {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("circuit size value (k): {k} is out of range [1, {max_k}]"),
            ));
        }

        let domain = EvaluationDomain::new(cs.degree() as u32, k.into());

        // Finalizing `cs` replaces its selectors with fixed columns.
        let cs = cs.into_finalized();

        let phase0_commitment =
            PCS::deserialize_commitment(reader, format, &cs.fixed_polys_labels())?;

        Ok(Self::from_parts(domain, phase0_commitment, cs))
    }

    /// Writes a verifying key to a vector of bytes using [`Self::write`].
    pub fn to_bytes(&self, format: SerdeFormat) -> Vec<u8> {
        let mut bytes = Vec::<u8>::with_capacity(self.bytes_length(format));
        Self::write(self, &mut bytes, format).expect("Writing to vector should not fail");
        bytes
    }

    /// Reads a verification key from a slice of bytes using [`Self::read`].
    pub fn from_bytes<ConcreteCircuit: Circuit<F>>(
        mut bytes: &[u8],
        format: SerdeFormat,
        #[cfg(feature = "circuit-params")] params: ConcreteCircuit::Params,
    ) -> io::Result<Self> {
        Self::read::<_, ConcreteCircuit>(
            &mut bytes,
            format,
            #[cfg(feature = "circuit-params")]
            params,
        )
    }
}

/// A placeholder verifying key: the key of an empty constraint system over the
/// smallest evaluation domain (`k = 1`, `omega = -1`), with a zero
/// `transcript_repr`. It does not verify any meaningful circuit.
impl<F: WithSmallOrderMulGroup<3> + WithExtension, PCS: PolynomialCommitmentScheme<F>> Default
    for VerifyingKey<F, PCS>
{
    fn default() -> Self {
        let mut cs = ConstraintSystem::default();
        cs.ext_degree = F::Ext::DEGREE;
        let cs_degree = cs.degree();
        VerifyingKey {
            domain: EvaluationDomain::new(cs_degree as u32, 1),
            phase0_commitment: PCS::Commitment::default(),
            cs,
            cs_degree,
            transcript_repr: F::default(),
        }
    }
}

impl<F: WithExtension, PCS: PolynomialCommitmentScheme<F>> VerifyingKey<F, PCS> {
    /// Returns `n`
    pub fn n(&self) -> u64 {
        self.domain.n
    }

    /// Return the bytes_length of a VerifyingKey
    pub fn bytes_length(&self, format: SerdeFormat) -> usize {
        // The header [`Self::write`] emits: the version byte and `k`.
        const HEADER_BYTES: usize = 1 + 1;

        HEADER_BYTES + self.phase0_commitment.byte_length(format)
    }

    fn from_parts(
        domain: EvaluationDomain<F>,
        phase0_commitment: PCS::Commitment,
        cs: ConstraintSystem<F>,
    ) -> Self
    where
        F: HashToField,
    {
        // Compute cached values.
        let cs_degree = cs.degree();

        let mut vk = Self {
            domain,
            phase0_commitment,
            cs,
            cs_degree,
            // Temporary, this is not pinned.
            transcript_repr: F::ZERO,
        };

        let mut hasher =
            Blake2bParams::new().hash_length(64).personal(b"Halo2-Verify-Key").to_state();

        // We serialise the commitments of the VK to get the `transcript_repr`.
        let mut buffer = Vec::new();
        buffer.push(VERSION);
        let k = &vk.domain.k();
        assert!(*k <= F::S);
        buffer.push(*k as u8);
        vk.phase0_commitment
            .write(&mut buffer, SerdeFormat::RawBytesUnchecked)
            .expect("Failed to write to buffer - this is a bug.");

        // We use the debug implementation to add the gates and domain to the hashed
        // buffer. We should eventually move away from debug implementation for
        // this purpose. See https://github.com/midnightntwrk/halo2/issues/5
        buffer.extend_from_slice(format!("{:?}", vk.get_domain().pinned()).as_bytes());
        buffer.extend_from_slice(format!("{:?}", vk.cs().pinned()).as_bytes());

        hasher.update(&buffer);

        // Hash in final Blake2bState
        vk.transcript_repr = F::hash_to_field(hasher.finalize().as_array());

        vk
    }

    /// Hashes a verification key into a transcript.
    pub fn hash_into<T>(&self, transcript: &mut T) -> io::Result<()>
    where
        F: Hashable<T::Hash>,
        T: Transcript,
    {
        self.absorb_into(transcript).map(|_| ())
    }

    /// Obtains a pinned representation of this verification key that contains
    /// the minimal information necessary to reconstruct the verification key.
    pub fn pinned(&self) -> PinnedVerificationKey<'_, F, PCS> {
        PinnedVerificationKey {
            domain: self.domain.pinned(),
            phase0_commitment: &self.phase0_commitment,
            cs: self.cs.pinned(),
        }
    }

    /// The commitment to the phase-0 group, the polynomials of
    /// [`ConstraintSystem::fixed_polys_labels`]: every fixed column, then the
    /// fixed permutation polynomials.
    pub fn phase0_commitment(&self) -> &PCS::Commitment {
        &self.phase0_commitment
    }

    /// Returns `ConstraintSystem`
    pub fn cs(&self) -> &ConstraintSystem<F> {
        &self.cs
    }

    /// Returns representative of this `VerifyingKey` in transcripts
    pub fn transcript_repr(&self) -> F {
        self.transcript_repr
    }
}

/// Minimal representation of a verification key that can be used to identify
/// its active contents.
#[allow(dead_code)]
#[derive(Debug)]
pub struct PinnedVerificationKey<'a, F: WithExtension, PCS: PolynomialCommitmentScheme<F>> {
    domain: PinnedEvaluationDomain<'a, F>,
    cs: PinnedConstraintSystem<'a, F>,
    phase0_commitment: &'a PCS::Commitment,
}
/// This is a proving key which allows for the creation of proofs for a
/// particular circuit.
#[derive(Debug)]
pub struct ProvingKey<F: WithExtension, PCS: PolynomialCommitmentScheme<F>> {
    pub(crate) vk: VerifyingKey<F, PCS>,
    /// The FFTs over the domain of `vk`. Not serialized: built from `vk`.
    pub(crate) fft_domain: FftDomain<F>,
    pub(crate) l0: Polynomial<F, ExtendedLagrangeCoeff>,
    pub(crate) l_last: Polynomial<F, ExtendedLagrangeCoeff>,
    pub(crate) l_active_row: Polynomial<F, ExtendedLagrangeCoeff>,
    pub(crate) fixed_values: Vec<Polynomial<F, LagrangeCoeff>>,
    pub(crate) fixed_cosets: Vec<Polynomial<F, ExtendedLagrangeCoeff>>,
    pub(crate) phase0_polys: argument::prover::KeyGroup<F>,
    pub(crate) sigmas: permutation::Sigmas<F>,
    pub(crate) ev: Evaluator<F>,
    /// Region layout captured during keygen, consumed during proving to skip
    /// the shape pass. `None` means no cached layout is available (either the
    /// `FloorPlanner` does not support capture, or the key was deserialized);
    /// in that case the prover falls back to running the shape pass itself.
    pub(crate) region_starts: Option<Vec<crate::circuit::RegionStart>>,
}

/// The fixed polynomials of a proving key, derived from `fixed_values`, the
/// fixed columns in Lagrange form, and `sigmas`, the fixed permutation
/// polynomials in Lagrange form:
/// * the phase-0 group, of [`ConstraintSystem::fixed_polys_labels`], in
///   coefficient form; `vk_repr` is the `transcript_repr` of the verifying key
///   holding its commitment;
/// * every fixed column over the extended domain;
/// * the permutation polynomials in the bases the prover reads them in.
///
/// # Panics
///
/// Panics if `sigmas` does not hold one polynomial per column of the
/// permutation argument.
#[allow(clippy::type_complexity)]
pub(in crate::plonk) fn build_phase0_polys<F: WithExtension>(
    fft_domain: &FftDomain<F>,
    cs: &ConstraintSystem<F>,
    vk_repr: F,
    fixed_values: &[Polynomial<F, LagrangeCoeff>],
    sigmas: Vec<Polynomial<F, LagrangeCoeff>>,
) -> (
    argument::prover::KeyGroup<F>,
    Vec<Polynomial<F, ExtendedLagrangeCoeff>>,
    permutation::Sigmas<F>,
) {
    let sigma_labels = cs.permutation.polynomial_labels();
    assert_eq!(
        sigmas.len(),
        sigma_labels.len(),
        "the number of permutation polynomials does not match the number of permutation columns"
    );

    let fixed_coeffs: Vec<_> = fixed_values
        .par_iter()
        .map(|poly| fft_domain.lagrange_to_coeff(poly.clone()))
        .collect();
    let fixed_cosets = fixed_coeffs
        .par_iter()
        .map(|poly| fft_domain.coeff_to_extended(poly.clone()))
        .collect();

    let mut group: BTreeMap<_, _> = fixed_coeffs
        .into_iter()
        .enumerate()
        .map(|(i, poly)| (PolynomialLabel::Fixed(i), poly))
        .collect();

    let (sigma_coeffs, sigma_cosets) =
        permutation::keygen::compute_polys_and_cosets(fft_domain, &cs.permutation, &sigmas);
    group.extend(sigma_labels.into_iter().zip(sigma_coeffs));

    (
        argument::prover::KeyGroup::new(group, vk_repr),
        fixed_cosets,
        permutation::Sigmas {
            values: sigmas,
            cosets: sigma_cosets,
        },
    )
}

impl<F, PCS> ProvingKey<F, PCS>
where
    F: WithExtension,
    PCS: PolynomialCommitmentScheme<F>,
{
    /// Get the underlying [`VerifyingKey`].
    pub fn get_vk(&self) -> &VerifyingKey<F, PCS> {
        &self.vk
    }

    /// Gets the total number of bytes in the serialization of `self`
    pub fn bytes_length(&self, format: SerdeFormat) -> usize {
        // `l0`, `l_last`, `l_active_row`, the fixed polynomials and their
        // cosets are not written: [`Self::read`] recomputes them.
        self.vk.bytes_length(format)
            + polynomial_slice_byte_length(&self.fixed_values)
            + polynomial_slice_byte_length(&self.sigmas.values)
    }
}

impl<F, PCS> ProvingKey<F, PCS>
where
    F: WithSmallOrderMulGroup<3> + WithExtension + HashToField + SerdeObject,
    PCS: PolynomialCommitmentScheme<F>,
{
    /// Writes a proving key to a buffer: the verifying key, with its curve
    /// elements serialized according to `format` (see [`SerdeFormat`]),
    /// followed by the rest of the data, as field polynomials.
    pub fn write<W: io::Write>(&self, writer: &mut W, format: SerdeFormat) -> io::Result<()> {
        self.vk.write(writer, format)?;
        write_polynomial_slice(&self.fixed_values, writer)?;
        // Only the Lagrange form is written: [`Self::read`] derives the
        // coefficient form and the cosets from it.
        write_polynomial_slice(&self.sigmas.values, writer)?;
        Ok(())
    }

    /// Reads a proving key from a buffer.
    /// Does so by reading verification key first, and then deserializing the
    /// rest of the file into the remaining proving key data.
    ///
    /// Curve elements are parsed according to `format` (see [`SerdeFormat`]).
    /// A key written with `RawBytes` can also be read with
    /// `RawBytesUnchecked`, with which no check on its elements is guaranteed:
    /// only use it on a key from a trusted source.
    ///
    /// The field elements of the key are read in their internal representation
    /// in every format, with the checks of their [`SerdeObject`]
    /// implementation: BLS12-381 scalars are not checked to be reduced.
    pub fn read<R: io::Read, ConcreteCircuit: Circuit<F>>(
        reader: &mut R,
        format: SerdeFormat,
        #[cfg(feature = "circuit-params")] params: ConcreteCircuit::Params,
    ) -> io::Result<Self> {
        Self::read_with_max_k::<R, ConcreteCircuit>(
            reader,
            format,
            None,
            #[cfg(feature = "circuit-params")]
            params,
        )
    }

    /// Like [`Self::read`], but fails if the key's `k` exceeds `max_k`,
    /// before allocating anything of that size.
    pub fn read_with_max_k<R: io::Read, ConcreteCircuit: Circuit<F>>(
        reader: &mut R,
        format: SerdeFormat,
        max_k: Option<u32>,
        #[cfg(feature = "circuit-params")] params: ConcreteCircuit::Params,
    ) -> io::Result<Self> {
        let vk = VerifyingKey::<F, PCS>::read::<R, ConcreteCircuit>(
            reader,
            format,
            #[cfg(feature = "circuit-params")]
            params,
        )?;
        let k = vk.domain.k();
        if max_k.is_some_and(|max_k| k > max_k) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "circuit size value (k): {k} exceeds the maximum {}",
                    max_k.unwrap()
                ),
            ));
        }
        let fft_domain = FftDomain::new(&vk.domain);
        let [l0, l_last, l_active_row] = compute_lagrange_polys(&vk, &fft_domain, &vk.cs);
        let fixed_values: Vec<_> = read_polynomial_vec(reader, format)?;
        let permutations: Vec<_> = read_polynomial_vec(reader, format)?;
        if permutations.len() != vk.cs.permutation.columns.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "{} permutation polynomials, expected {}",
                    permutations.len(),
                    vk.cs.permutation.columns.len()
                ),
            ));
        }
        let (phase0_polys, fixed_cosets, sigmas) = build_phase0_polys(
            &fft_domain,
            &vk.cs,
            vk.transcript_repr,
            &fixed_values,
            permutations,
        );
        let ev = Evaluator::new(vk.cs());
        Ok(Self {
            vk,
            fft_domain,
            l0,
            l_last,
            l_active_row,
            fixed_values,
            fixed_cosets,
            phase0_polys,
            sigmas,
            ev,
            // The region layout is not serialized: the first proof produced
            // from a deserialized key will re-run the shape pass. Subsequent
            // proofs from the same in-memory key still pay that cost unless
            // the caller caches the layout externally.
            region_starts: None,
        })
    }

    /// Writes a proving key to a vector of bytes using [`Self::write`].
    pub fn to_bytes(&self, format: SerdeFormat) -> Vec<u8> {
        let mut bytes = Vec::<u8>::with_capacity(self.bytes_length(format));
        Self::write(self, &mut bytes, format).expect("Writing to vector should not fail");
        bytes
    }

    /// Reads a proving key from a slice of bytes using [`Self::read`].
    pub fn from_bytes<ConcreteCircuit: Circuit<F>>(
        mut bytes: &[u8],
        format: SerdeFormat,
        #[cfg(feature = "circuit-params")] params: ConcreteCircuit::Params,
    ) -> io::Result<Self> {
        Self::read::<_, ConcreteCircuit>(
            &mut bytes,
            format,
            #[cfg(feature = "circuit-params")]
            params,
        )
    }
}

impl<F: WithExtension, PCS: PolynomialCommitmentScheme<F>> VerifyingKey<F, PCS> {
    /// Get the underlying [`EvaluationDomain`].
    pub fn get_domain(&self) -> &EvaluationDomain<F> {
        &self.domain
    }

    /// The labels of the phase1 group: the advice columns and the logup
    /// multiplicities.
    pub(crate) fn phase1_labels(&self) -> Vec<PolynomialLabel> {
        (self.cs.advice_labels().into_iter())
            .chain((0..self.cs.lookups.len()).map(PolynomialLabel::LogupMultiplicities))
            .collect()
    }

    /// The labels of the phase2 group: the permutation accumulators, the logup
    /// helpers and aggregators, and the trash polynomials, as given by
    /// [`argument::coordinates`].
    pub(crate) fn phase2_labels(&self) -> Vec<PolynomialLabel> {
        let mut labels = self.cs.permutation.accumulator_labels(self.cs_degree);
        for (argument_index, logup_argument) in self.cs.lookups.iter().enumerate() {
            for j in 0..logup_argument.num_chunks(self.cs_degree) {
                labels.push(PolynomialLabel::LogupHelper(argument_index, j));
            }
        }
        labels.extend((0..self.cs.lookups.len()).map(PolynomialLabel::LogupAggregator));
        labels.extend((self.cs.trashcans.iter()).map(|t| PolynomialLabel::Trash(t.argument_index)));
        labels.into_iter().flat_map(argument::coordinates::<F>).collect()
    }
}

/// Evaluates the identities at the evaluation challenge `x` and batches them
/// with `y`, the same way the prover batches them into the quotient's numerator
/// `nu(X)`.
///
/// # Returns
///
/// `nu(x)`, which must equal `h(x) * (x^n - 1)` for the quotient `h(X)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn evaluate_identities<'a, F, PCS>(
    vk: &'a VerifyingKey<F, PCS>,
    instance_evals: &'a [F::Ext],
    phase0_evals: &BTreeMap<PolynomialLabel, Vec<argument::Evaluation<F::Ext>>>,
    phase1_evals: &BTreeMap<PolynomialLabel, Vec<argument::Evaluation<F::Ext>>>,
    phase2_evals: &BTreeMap<PolynomialLabel, Vec<argument::Evaluation<F::Ext>>>,
    x: F::Ext,
    xn: F::Ext,
    beta: F::Ext,
    gamma: F::Ext,
    theta: F::Ext,
    trash_challenge: F::Ext,
    y: F::Ext,
) -> F::Ext
where
    F: WithExtension,
    PCS: PolynomialCommitmentScheme<F>,
{
    // The advice evaluations in the order of `cs.advice_queries`, which is how
    // the identities index them. In the phase1 group, each column's follow the
    // order of its queries.
    let mut next = vec![0; vk.cs.num_advice_columns];
    let advice_evals: Vec<F::Ext> = vk
        .cs
        .advice_queries
        .iter()
        .map(|(column, _)| {
            let i = column.index();
            let eval = phase1_evals[&PolynomialLabel::Advice(i)][next[i]].eval();
            next[i] += 1;
            eval
        })
        .collect();
    let advice_evals = &advice_evals[..];

    // Likewise for the fixed evaluations, from the phase-0 group.
    let mut next = vec![0; vk.cs.num_fixed_columns];
    let fixed_evals: Vec<F::Ext> = vk
        .cs
        .fixed_queries
        .iter()
        .map(|(column, _)| {
            let i = column.index();
            let eval = phase0_evals[&PolynomialLabel::Fixed(i)][next[i]].eval();
            next[i] += 1;
            eval
        })
        .collect();
    let fixed_evals = &fixed_evals[..];

    let blinding_factors = vk.cs.blinding_factors();
    let l_evals = vk.domain.l_i_range(x, xn, (-((blinding_factors + 1) as i32))..=0);
    assert_eq!(l_evals.len(), 2 + blinding_factors);
    let l_last = l_evals[0];
    let l_blind: F::Ext = l_evals[1..(1 + blinding_factors)]
        .iter()
        .fold(F::Ext::ZERO, |acc, eval| acc + eval);
    let l_0 = l_evals[1 + blinding_factors];
    // Evaluate the circuit using the custom gates provided
    vk.cs
        .gates
        .iter()
        .flat_map(move |gate| {
            gate.polynomials().iter().map(move |poly| {
                poly.evaluate(
                    &F::Ext::from,
                    &|_| panic!("virtual selectors are removed during optimization"),
                    &|query| fixed_evals[query.index.unwrap()],
                    &|query| advice_evals[query.index.unwrap()],
                    &|query| instance_evals[query.index.unwrap()],
                    &|a| -a,
                    &|a, b| a + b,
                    &|a, b| a * b,
                    &|a, scalar| a * scalar,
                )
            })
        })
        .chain(expressions(
            vk,
            &vk.cs.permutation,
            phase0_evals,
            phase2_evals,
            advice_evals,
            fixed_evals,
            instance_evals,
            l_0,
            l_last,
            l_blind,
            beta,
            gamma,
            x,
        ))
        .chain(
            vk.cs
                .lookups
                .iter()
                .map(|l| l.chunk_by_degree(vk.cs_degree))
                .enumerate()
                .flat_map(move |(argument_index, argument)| {
                    argument
                        .expressions(
                            argument_index,
                            phase1_evals,
                            phase2_evals,
                            l_0,
                            l_last,
                            l_blind,
                            theta,
                            beta,
                            advice_evals,
                            fixed_evals,
                            instance_evals,
                        )
                        .collect::<Vec<_>>()
                }),
        )
        .chain(vk.cs.trashcans.iter().flat_map(move |argument| {
            argument.expressions(
                phase2_evals,
                trash_challenge,
                advice_evals,
                fixed_evals,
                instance_evals,
            )
        }))
        .fold(F::Ext::ZERO, |acc, eval| acc * y + eval)
}
