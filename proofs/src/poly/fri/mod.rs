//! The FRI polynomial commitment scheme, without zero knowledge.
//!
//! A group of polynomials over `F` of degree below `n = 2^k` is committed to as
//! the Merkle root of their evaluations on the coset `g·⟨ω⟩` of size
//! `N = 2^LOG_BLOWUP · n`, where `g` is the multiplicative generator of `F`.
//! The evaluations are stored in bit-reversed order, so that the evaluations
//! at `x` and `-x` are adjacent: a leaf holds both rows.
//!
//! The openings `f_j(z_j) = v_j` at points of `F::Ext` are batched, with a
//! random `α`, into the quotient `Q(X) = Σ_j α^j (f_j(X) - v_j) / (X - z_j)`,
//! a polynomial of degree below `n` exactly when the claimed evaluations are
//! right. Its degree is then tested with FRI: `k` rounds of binary folding,
//! down to a constant, followed by [`FriPCS::NUM_QUERIES`] queries.
//!
//! **This scheme does not hide the committed polynomials**: each query reveals
//! their evaluations at two points of the coset.

mod merkle;

use std::{
    collections::BTreeMap,
    hash::Hash,
    io::{self, Read},
};

use ff::{Field, PrimeField};
use merkle::{Digest, MerkleTree, hash_leaf, verify_path};
use midnight_curves::{
    ff_ext::{ExtensionField, WithExtension},
    fft::best_fft,
};
use rayon::prelude::*;

use crate::{
    poly::{
        Error, Polynomial, PolynomialBasis, PolynomialRepresentation, ProverQuery, VerifierQuery,
        commitment::{Guard, PolynomialCommitmentScheme},
        query::PolynomialLabel,
    },
    transcript::{FieldEncoding, Hashable, Transcript, TranscriptField, TranscriptHash},
    utils::{
        arithmetic::{kate_division, powers},
        helpers::{ProcessedSerdeObject, SerdeFormat},
    },
};

/// The [FRI scheme](self), at rate `2^-LOG_BLOWUP`: the ratio between the
/// degree bound and the size of the evaluation domain.
#[derive(Clone, Debug)]
pub struct FriPCS<const LOG_BLOWUP: u32 = 1>;

impl<const LOG_BLOWUP: u32> FriPCS<LOG_BLOWUP> {
    /// The conjectured security of the low-degree test, in bits.
    pub const SECURITY_BITS: usize = 100;

    /// The number of FRI queries, the least with
    /// `NUM_QUERIES · LOG_BLOWUP ≥ SECURITY_BITS`.
    pub const NUM_QUERIES: usize = Self::SECURITY_BITS.div_ceil(LOG_BLOWUP as usize);
}

/// The parameters of the [FRI scheme](self): the `k` they were generated for.
#[derive(Clone, Debug)]
pub struct FriParams {
    k: u32,
}

/// The verification guard of the [FRI scheme](self). The opening proof is
/// fully checked by `multi_prepare`, so the guard always passes.
#[derive(Debug)]
pub struct FriGuard;

impl Guard<()> for FriGuard {
    fn verify(self, _params: &()) -> Result<(), Error> {
        Ok(())
    }
}

/// A commitment of the [FRI scheme](self): the Merkle root of the evaluations
/// of the committed polynomials, and their labels.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct FriCommitment {
    root: Digest,
    labels: Vec<PolynomialLabel>,
}

/// A commitment is serialized as its root, or as no bytes if it holds no
/// polynomial.
impl ProcessedSerdeObject for FriCommitment {
    fn read<R: io::Read>(reader: &mut R, _format: SerdeFormat) -> io::Result<Self> {
        let mut root = Digest::default();
        reader.read_exact(&mut root)?;
        Ok(FriCommitment {
            root,
            labels: vec![],
        })
    }

    fn write<W: io::Write>(&self, writer: &mut W, _format: SerdeFormat) -> io::Result<()> {
        match self.labels.is_empty() {
            true => Ok(()),
            false => writer.write_all(&self.root),
        }
    }

    fn byte_length(&self, _format: SerdeFormat) -> usize {
        match self.labels.is_empty() {
            true => 0,
            false => self.root.len(),
        }
    }
}

/// A commitment is absorbed as its root. Merkle digests of the opening proof
/// are written to the transcript as commitments without labels.
impl<H: TranscriptHash<Input = Vec<u8>>> Hashable<H> for FriCommitment {
    fn to_input(&self) -> Vec<u8> {
        self.root.to_vec()
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.root.to_vec()
    }

    fn read(buffer: &mut impl Read) -> io::Result<Self> {
        <Self as ProcessedSerdeObject>::read(buffer, SerdeFormat::Processed)
    }
}

fn write_digest<T>(transcript: &mut T, root: Digest) -> io::Result<()>
where
    FriCommitment: Hashable<T::Hash>,
    T: Transcript,
{
    transcript.write(&FriCommitment {
        root,
        labels: vec![],
    })
}

fn read_digest<T>(transcript: &mut T) -> io::Result<Digest>
where
    FriCommitment: Hashable<T::Hash>,
    T: Transcript,
{
    Ok(transcript.read::<FriCommitment>()?.root)
}

/// `i` with its `bits` lowest bits reversed, for `i < 2^bits`.
fn bit_reverse(i: usize, bits: u32) -> usize {
    match bits {
        0 => 0,
        _ => i.reverse_bits() >> (usize::BITS - bits),
    }
}

fn bit_reverse_permute<T>(values: &mut [T]) {
    let bits = values.len().trailing_zeros();
    for i in 0..values.len() {
        let j = bit_reverse(i, bits);
        if i < j {
            values.swap(i, j);
        }
    }
}

/// A primitive `2^log_n`-th root of unity.
fn root_of_unity<F: PrimeField>(log_n: u32) -> F {
    assert!(
        log_n <= F::S,
        "the field has no subgroup of order 2^{log_n}"
    );
    F::ROOT_OF_UNITY.pow_vartime([1u64 << (F::S - log_n)])
}

/// Replaces every value of `values` by the sum of the values up to it.
fn prefix_sums<F: Field>(values: &mut [F]) {
    (1..values.len()).for_each(|i| values[i] += values[i - 1]);
}

/// The coefficients of `poly`.
///
/// # Panics
///
/// Panics if `poly` is in extended Lagrange form.
fn coefficients<F: PrimeField, B: PolynomialRepresentation>(poly: &Polynomial<F, B>) -> Vec<F> {
    let mut values = poly.values.clone();
    let deltas = match B::BASIS {
        PolynomialBasis::Coeff => return values,
        PolynomialBasis::Lagrange => 0,
        PolynomialBasis::LagrangeDelta => 1,
        PolynomialBasis::LagrangeDoubleDelta => 2,
        PolynomialBasis::ExtendedLagrange => {
            panic!("FRI does not commit to polynomials in extended Lagrange form")
        }
    };
    (0..deltas).for_each(|_| prefix_sums(&mut values));
    let log_n = values.len().trailing_zeros();
    best_fft(
        &mut values,
        root_of_unity::<F>(log_n).invert().unwrap(),
        log_n,
    );
    let n_inv = F::from(values.len() as u64).invert().unwrap();
    values.par_iter_mut().for_each(|c| *c *= n_inv);
    values
}

/// The evaluations of the polynomial of coefficients `coeffs` on the coset
/// `g·⟨ω⟩` of size `2^log_n`, in bit-reversed order.
fn lde<F: PrimeField>(coeffs: &[F], log_n: u32) -> Vec<F> {
    let mut values = vec![F::ZERO; 1 << log_n];
    values[..coeffs.len()].copy_from_slice(coeffs);
    let g = F::MULTIPLICATIVE_GENERATOR;
    values[..coeffs.len()]
        .par_chunks_mut(1 << 10)
        .enumerate()
        .for_each(|(i, chunk)| {
            let mut g_j = g.pow_vartime([(i << 10) as u64]);
            for c in chunk {
                *c *= g_j;
                g_j *= g;
            }
        });
    best_fft(&mut values, root_of_unity::<F>(log_n), log_n);
    bit_reverse_permute(&mut values);
    values
}

/// The bytes of leaf `j` of the tree of `columns`: the rows `2j` and `2j + 1`.
fn leaf_bytes<F: FieldEncoding>(columns: &[Vec<F>], j: usize) -> Vec<u8> {
    let rows = [2 * j, 2 * j + 1];
    rows.iter()
        .flat_map(|&row| columns.iter().flat_map(move |c| c[row].encode()))
        .collect()
}

/// The values of leaf `j` of the tree of `columns`, in the order of
/// [`leaf_bytes`].
fn leaf_values<F: Copy>(columns: &[Vec<F>], j: usize) -> Vec<F> {
    let rows = [2 * j, 2 * j + 1];
    rows.iter().flat_map(|&row| columns.iter().map(move |c| c[row])).collect()
}

fn merkle_tree<F: FieldEncoding>(columns: &[Vec<F>]) -> MerkleTree {
    let num_leaves = columns[0].len() / 2;
    let leaves = (0..num_leaves).into_par_iter();
    MerkleTree::new(leaves.map(|j| hash_leaf(&leaf_bytes(columns, j))).collect())
}

/// The evaluations of the committed polynomials of a group, and their tree.
struct CommittedGroup<F> {
    ldes: Vec<Vec<F>>,
    tree: MerkleTree,
}

fn commit_group<F: PrimeField + FieldEncoding>(coeffs: &[&[F]], log_n: u32) -> CommittedGroup<F> {
    let ldes: Vec<_> = coeffs.par_iter().map(|c| lde(c, log_n)).collect();
    let tree = merkle_tree(&ldes);
    CommittedGroup { ldes, tree }
}

/// The basis `e_0, ..., e_{D-1}` of `E` over `F`.
fn basis<F: Field, E: ExtensionField<F>>() -> Vec<E> {
    let unit = |i| {
        E::from_coords(
            &(0..E::DEGREE)
                .map(|j| if i == j { F::ONE } else { F::ZERO })
                .collect::<Vec<_>>(),
        )
    };
    (0..E::DEGREE).map(unit).collect()
}

/// Folds `layer`, the evaluations of a polynomial `f(X) = f_e(X^2) + X
/// f_o(X^2)` on the coset `shift·⟨ω^(2^r)⟩` in bit-reversed order, into the
/// evaluations of `f_e + β f_o` on the coset of the squares.
///
/// `inv_omegas` holds `ω^-t` for every `t` below half the size of the first
/// layer.
fn fold<F: PrimeField, E: ExtensionField<F>>(
    layer: &[E],
    beta: E,
    shift_inv: F,
    inv_omegas: &[F],
    r: u32,
) -> Vec<E> {
    let half = layer.len() / 2;
    let bits = half.trailing_zeros();
    (0..half)
        .into_par_iter()
        .map(|j| {
            let (a, b) = (layer[2 * j], layer[2 * j + 1]);
            let x_inv = shift_inv * inv_omegas[bit_reverse(j, bits) << r];
            ((a + b) + beta * (a - b) * x_inv) * F::TWO_INV
        })
        .collect()
}

/// Samples an index below `2^bits`.
fn sample_index<F, T>(transcript: &mut T, bits: u32) -> usize
where
    F: PrimeField + TranscriptField<T::Hash>,
    T: Transcript,
{
    let challenge: F = transcript.squeeze_challenge();
    let repr = challenge.to_repr();
    let bytes: [u8; 8] = repr.as_ref()[..8].try_into().unwrap();
    (u64::from_le_bytes(bytes) as usize) & ((1 << bits) - 1)
}

impl<F, const LOG_BLOWUP: u32> PolynomialCommitmentScheme<F> for FriPCS<LOG_BLOWUP>
where
    F: WithExtension + FieldEncoding,
    F::Ext: FieldEncoding,
{
    type Parameters = FriParams;
    type VerifierParameters = ();
    type Commitment = FriCommitment;
    type VerificationGuard = FriGuard;

    fn gen_params(k: u32) -> FriParams {
        assert!(k + LOG_BLOWUP <= F::S, "k is too large for the field");
        FriParams { k }
    }

    fn max_k(params: &FriParams) -> u32 {
        params.k
    }

    fn get_verifier_params(_params: &FriParams) {}

    fn commit_many<B: PolynomialRepresentation>(
        params: &FriParams,
        polynomials: &[&Polynomial<F, B>],
        labels: &[PolynomialLabel],
    ) -> FriCommitment {
        assert_eq!(
            polynomials.len(),
            labels.len(),
            "polynomials and labels must have the same length"
        );
        PolynomialLabel::assert_distinct(labels);
        if polynomials.is_empty() {
            return FriCommitment::default();
        }
        let k = polynomials[0].len().trailing_zeros();
        assert!(
            k <= params.k,
            "the parameters do not support polynomials of 2^{k} coefficients"
        );
        let coeffs: Vec<_> = polynomials.par_iter().map(|p| coefficients(p)).collect();
        let coeffs: Vec<_> = coeffs.iter().map(Vec::as_slice).collect();
        let group = commit_group(&coeffs, k + LOG_BLOWUP);
        FriCommitment {
            root: group.tree.root(),
            labels: labels.to_vec(),
        }
    }

    fn read_commitment<T>(
        transcript: &mut T,
        labels: &[PolynomialLabel],
    ) -> io::Result<FriCommitment>
    where
        FriCommitment: Hashable<T::Hash>,
        T: Transcript,
    {
        PolynomialLabel::assert_distinct(labels);
        if labels.is_empty() {
            return Ok(FriCommitment::default());
        }
        Ok(FriCommitment {
            root: read_digest(transcript)?,
            labels: labels.to_vec(),
        })
    }

    fn write_commitment<T>(transcript: &mut T, commitment: &FriCommitment) -> io::Result<()>
    where
        FriCommitment: Hashable<T::Hash>,
        T: Transcript,
    {
        match commitment.labels.is_empty() {
            true => Ok(()),
            false => transcript.write(commitment),
        }
    }

    fn deserialize_commitment<R: Read>(
        reader: &mut R,
        format: SerdeFormat,
        labels: &[PolynomialLabel],
    ) -> io::Result<FriCommitment> {
        PolynomialLabel::assert_distinct(labels);
        if labels.is_empty() {
            return Ok(FriCommitment::default());
        }
        let root = <FriCommitment as ProcessedSerdeObject>::read(reader, format)?.root;
        Ok(FriCommitment {
            root,
            labels: labels.to_vec(),
        })
    }

    fn multi_open<T>(
        _params: &FriParams,
        queries: &[ProverQuery<F>],
        transcript: &mut T,
    ) -> Result<(), Error>
    where
        F: TranscriptField<T::Hash> + Hash + Ord,
        F::Ext: TranscriptField<T::Hash>,
        FriCommitment: Hashable<T::Hash>,
        T: Transcript,
    {
        let io_err = |_| Error::OpeningError;
        if queries.is_empty() {
            return Ok(());
        }

        // The queried groups, in the order of their labels, which the verifier
        // can reproduce from the commitments.
        let mut groups = BTreeMap::new();
        for q in queries {
            if !q.group_labels.contains(&q.label) {
                return Err(Error::OpeningError);
            }
            groups.entry(q.group_labels.to_vec()).or_insert(q.group_polys);
        }
        let n = queries[0].poly().len();
        if groups.values().any(|polys| polys.iter().any(|p| p.len() != n)) {
            return Err(Error::OpeningError);
        }
        let k = n.trailing_zeros();
        let log_n = k + LOG_BLOWUP;
        let committed: Vec<_> = (groups.values())
            .map(|polys| {
                let coeffs: Vec<_> = polys.iter().map(|p| &p[..]).collect();
                commit_group(&coeffs, log_n)
            })
            .collect();

        // The batched quotient, in coefficient form.
        let alpha: F::Ext = transcript.squeeze_challenge();
        let mut by_point: Vec<(F::Ext, Vec<F::Ext>)> = vec![];
        for (q, alpha_j) in queries.iter().zip(powers(alpha)) {
            let i = match by_point.iter().position(|(z, _)| *z == q.point) {
                Some(i) => i,
                None => {
                    by_point.push((q.point, vec![F::Ext::ZERO; n]));
                    by_point.len() - 1
                }
            };
            let acc = &mut by_point[i].1;
            acc.par_iter_mut()
                .zip(q.poly().par_iter())
                .for_each(|(a, c)| *a += alpha_j * *c);
        }
        let mut quotient = vec![F::Ext::ZERO; n];
        for (z, numerator) in &by_point {
            let q = kate_division(numerator, *z);
            quotient.par_iter_mut().zip(q.par_iter()).for_each(|(a, b)| *a += *b);
        }

        // Its evaluations, through those of its coordinates.
        let coords: Vec<_> = (0..F::Ext::DEGREE)
            .into_par_iter()
            .map(|i| {
                lde(
                    &quotient.iter().map(|c| c.coord(i)).collect::<Vec<_>>(),
                    log_n,
                )
            })
            .collect();
        let basis = basis::<F, F::Ext>();
        let mut layer: Vec<F::Ext> = (0..1 << log_n)
            .into_par_iter()
            .map(|t| basis.iter().zip(&coords).map(|(e, c)| *e * c[t]).sum())
            .collect();

        // Commit phase.
        let inv_omegas: Vec<F> = powers(root_of_unity::<F>(log_n).invert().unwrap())
            .take(1 << (log_n - 1))
            .collect();
        let mut shift_inv = F::MULTIPLICATIVE_GENERATOR.invert().unwrap();
        let mut layers = vec![];
        for r in 0..k {
            let beta: F::Ext = transcript.squeeze_challenge();
            layer = fold(&layer, beta, shift_inv, &inv_omegas, r);
            shift_inv = shift_inv.square();
            if r + 1 < k {
                let tree = merkle_tree(std::slice::from_ref(&layer));
                write_digest(transcript, tree.root()).map_err(io_err)?;
                layers.push((layer.clone(), tree));
            }
        }
        debug_assert!(layer.iter().all(|v| *v == layer[0]));
        transcript.write(&layer[0]).map_err(io_err)?;

        // Query phase.
        let indices: Vec<_> = (0..Self::NUM_QUERIES)
            .map(|_| sample_index::<F, T>(transcript, log_n - 1))
            .collect();
        for i in indices {
            for group in &committed {
                for v in leaf_values(&group.ldes, i) {
                    transcript.write(&v).map_err(io_err)?;
                }
                for d in group.tree.path(i) {
                    write_digest(transcript, d).map_err(io_err)?;
                }
            }
            for (r, (layer, tree)) in layers.iter().enumerate() {
                let i = i >> (r + 1);
                for v in leaf_values(std::slice::from_ref(layer), i) {
                    transcript.write(&v).map_err(io_err)?;
                }
                for d in tree.path(i) {
                    write_digest(transcript, d).map_err(io_err)?;
                }
            }
        }
        Ok(())
    }

    fn commitment_labels(commitment: &FriCommitment) -> Vec<PolynomialLabel> {
        commitment.labels.clone()
    }

    fn commitment_byte_length(n: usize) -> usize {
        match n {
            0 => 0,
            _ => Digest::default().len(),
        }
    }

    fn multi_prepare<'com, T>(
        k: u32,
        queries: &[VerifierQuery<'com, F, Self>],
        transcript: &mut T,
    ) -> Result<FriGuard, Error>
    where
        F: TranscriptField<T::Hash> + Hash + Ord,
        F::Ext: TranscriptField<T::Hash>,
        FriCommitment: Hashable<T::Hash> + 'com,
        T: Transcript,
    {
        let io_err = |_| Error::OpeningError;
        if queries.is_empty() {
            transcript.assert_empty().map_err(io_err)?;
            return Ok(FriGuard);
        }
        let log_n = k + LOG_BLOWUP;
        if log_n > F::S {
            return Err(Error::OpeningError);
        }

        // The queried groups, in the order of the prover, and the position of
        // every query in them: `(group, column)`.
        let mut groups = BTreeMap::new();
        for q in queries {
            groups.entry(q.commitment.labels.clone()).or_insert(q.commitment);
        }
        let positions = (queries.iter())
            .map(|q| {
                let group = groups.keys().position(|labels| *labels == q.commitment.labels);
                let column = q.commitment.labels.iter().position(|l| *l == q.label);
                Some((group?, column?))
            })
            .collect::<Option<Vec<_>>>()
            .ok_or(Error::OpeningError)?;

        // The distinct points, and the point of every query.
        let mut points: Vec<F::Ext> = vec![];
        let query_points: Vec<_> = (queries.iter())
            .map(|q| match points.iter().position(|z| *z == q.point) {
                Some(i) => i,
                None => {
                    points.push(q.point);
                    points.len() - 1
                }
            })
            .collect();

        let alpha: F::Ext = transcript.squeeze_challenge();
        let alphas: Vec<_> = powers(alpha).take(queries.len()).collect();
        let mut betas = vec![];
        let mut roots = vec![];
        for r in 0..k {
            betas.push(transcript.squeeze_challenge::<F::Ext>());
            if r + 1 < k {
                roots.push(read_digest(transcript).map_err(io_err)?);
            }
        }
        let constant: F::Ext = transcript.read().map_err(io_err)?;

        let indices: Vec<_> = (0..Self::NUM_QUERIES)
            .map(|_| sample_index::<F, T>(transcript, log_n - 1))
            .collect();
        let omega = root_of_unity::<F>(log_n);
        for i in indices {
            // The openings of the committed groups at the pair `i`.
            let mut opened = vec![];
            for (labels, commitment) in &groups {
                let values = (0..2 * labels.len())
                    .map(|_| transcript.read::<F>())
                    .collect::<io::Result<Vec<_>>>()
                    .map_err(io_err)?;
                let path: Vec<_> = (0..log_n - 1)
                    .map(|_| read_digest(transcript))
                    .collect::<io::Result<_>>()
                    .map_err(io_err)?;
                let leaf = hash_leaf(&values.iter().flat_map(|v| v.encode()).collect::<Vec<_>>());
                if !verify_path(&commitment.root, i, leaf, &path) {
                    return Err(Error::OpeningError);
                }
                opened.push(values);
            }

            // The quotient at `x` and `-x`.
            let mut x =
                F::MULTIPLICATIVE_GENERATOR * omega.pow_vartime([bit_reverse(i, log_n - 1) as u64]);
            let quotient_at = |x: F, row: usize| -> Option<F::Ext> {
                let mut numerators = vec![F::Ext::ZERO; points.len()];
                for (j, (group, column)) in positions.iter().enumerate() {
                    let width = opened[*group].len() / 2;
                    let f = F::Ext::from(opened[*group][row * width + column]);
                    numerators[query_points[j]] += alphas[j] * (f - queries[j].eval);
                }
                let denominators = points.iter().map(|z| (F::Ext::from(x) - z).invert());
                let mut sum = F::Ext::ZERO;
                for (num, den) in numerators.iter().zip(denominators) {
                    sum += *num * Option::<F::Ext>::from(den)?;
                }
                Some(sum)
            };
            let (Some(mut a_val), Some(mut b_val)) = (quotient_at(x, 0), quotient_at(-x, 1)) else {
                return Err(Error::OpeningError);
            };

            // Folding, checked against the committed layers.
            let mut index = i;
            for r in 0..k as usize {
                let x_inv = x.invert().unwrap();
                let folded = ((a_val + b_val) + betas[r] * (a_val - b_val) * x_inv) * F::TWO_INV;
                if r + 1 < k as usize {
                    let values: [F::Ext; 2] = [transcript.read(), transcript.read()]
                        .into_iter()
                        .collect::<io::Result<Vec<_>>>()
                        .map_err(io_err)?
                        .try_into()
                        .unwrap();
                    let path: Vec<_> = (0..log_n as usize - r - 2)
                        .map(|_| read_digest(transcript))
                        .collect::<io::Result<_>>()
                        .map_err(io_err)?;
                    let leaf =
                        hash_leaf(&values.iter().flat_map(|v| v.encode()).collect::<Vec<_>>());
                    if !verify_path(&roots[r], index >> 1, leaf, &path)
                        || values[index & 1] != folded
                    {
                        return Err(Error::OpeningError);
                    }
                    [a_val, b_val] = values;
                } else if folded != constant {
                    return Err(Error::OpeningError);
                }
                x = x.square();
                if index & 1 == 1 {
                    x = -x;
                }
                index >>= 1;
            }
            if k == 0 && (a_val != constant || b_val != constant) {
                return Err(Error::OpeningError);
            }
        }

        transcript.assert_empty().map_err(io_err)?;
        Ok(FriGuard)
    }
}

#[cfg(test)]
mod tests {
    use blake2b_simd::State as Blake2bState;
    use ff::Field;
    use rand_core::OsRng;

    use super::*;
    use crate::{
        poly::{Coeff, LagrangeCoeff},
        transcript::CircuitTranscript,
        utils::arithmetic::eval_polynomial,
    };

    type T = CircuitTranscript<Blake2bState>;

    /// Opens two groups, one committed in Lagrange form, at two points, and
    /// checks that the proof verifies, and that a wrong evaluation or an
    /// altered byte of the proof is rejected.
    fn roundtrip<F, const LOG_BLOWUP: u32>()
    where
        F: WithExtension + FieldEncoding + TranscriptField<Blake2bState> + Hash + Ord,
        F::Ext: FieldEncoding + TranscriptField<Blake2bState>,
    {
        let k = 4;
        let params = <FriPCS<LOG_BLOWUP> as PolynomialCommitmentScheme<F>>::gen_params(k);
        let random_poly = || (0..1 << k).map(|_| F::random(OsRng)).collect::<Vec<_>>();
        let poly = |values| Polynomial::<F, Coeff> {
            values,
            _marker: Default::default(),
        };
        let labels_a = [PolynomialLabel::Advice(0), PolynomialLabel::Advice(1)];
        let labels_b = [PolynomialLabel::Fixed(0)];
        let polys_a = [poly(random_poly()), poly(random_poly())];
        let lagrange_b = Polynomial::<F, LagrangeCoeff> {
            values: random_poly(),
            _marker: Default::default(),
        };
        let polys_b = [poly(coefficients(&lagrange_b))];

        let commitment_a = FriPCS::<LOG_BLOWUP>::commit_many(
            &params,
            &polys_a.iter().collect::<Vec<_>>(),
            &labels_a,
        );
        let commitment_b = FriPCS::<LOG_BLOWUP>::commit_many(&params, &[&lagrange_b], &labels_b);

        let [x, y] = [(); 2].map(|_| F::Ext::random(OsRng));
        let opened = [
            (&labels_a[..], &polys_a[..], 0, x),
            (&labels_a[..], &polys_a[..], 1, x),
            (&labels_b[..], &polys_b[..], 0, x),
            (&labels_a[..], &polys_a[..], 0, y),
        ];
        let evals: Vec<F::Ext> =
            opened.iter().map(|(_, polys, i, z)| eval_polynomial(&polys[*i], *z)).collect();

        let mut transcript = T::init();
        let queries: Vec<_> = (opened.iter())
            .map(|(labels, polys, i, z)| ProverQuery::new(labels, polys, *z, labels[*i].clone()))
            .collect();
        FriPCS::<LOG_BLOWUP>::multi_open(&params, &queries, &mut transcript).unwrap();
        let proof = transcript.finalize();

        let verify = |proof: &[u8], evals: &[F::Ext]| {
            let commitments = [&commitment_a, &commitment_a, &commitment_b, &commitment_a];
            let queries: Vec<_> = (opened.iter().zip(commitments).zip(evals))
                .map(|(((labels, _, i, z), c), e)| {
                    VerifierQuery::<F, FriPCS<LOG_BLOWUP>>::new(*z, c, labels[*i].clone(), *e)
                })
                .collect();
            let mut transcript = T::init_from_bytes(proof);
            FriPCS::<LOG_BLOWUP>::multi_prepare(k, &queries, &mut transcript).is_ok()
        };

        assert!(verify(&proof, &evals));

        let mut wrong_evals = evals.clone();
        wrong_evals[2] += F::Ext::ONE;
        assert!(!verify(&proof, &wrong_evals));

        for i in (0..proof.len()).step_by(proof.len() / 60) {
            let mut altered = proof.clone();
            altered[i] ^= 1;
            assert!(!verify(&altered, &evals), "altered byte {i} accepted");
        }
        assert!(!verify(&proof[..proof.len() - 1], &evals));
    }

    #[test]
    fn test_roundtrip_bls12_381() {
        roundtrip::<midnight_curves::Fq, 1>();
    }

    #[cfg(feature = "dev-curves")]
    #[test]
    fn test_roundtrip_goldilocks() {
        roundtrip::<midnight_curves::goldilocks::Goldilocks, 1>();
        roundtrip::<midnight_curves::goldilocks::Goldilocks, 2>();
        roundtrip::<midnight_curves::goldilocks::Goldilocks, 3>();
    }
}
