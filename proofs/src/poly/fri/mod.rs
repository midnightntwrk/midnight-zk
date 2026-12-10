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

pub mod merkle;

use std::{
    any::{Any, TypeId},
    collections::BTreeMap,
    hash::{DefaultHasher, Hash, Hasher},
    io::{self, Read},
    marker::PhantomData,
    sync::{Arc, Mutex},
};

use blake2b_simd::State as Blake2bState;
use ff::{Field, PrimeField};
use merkle::{BATCH, Digest, MerkleHash, MerkleTree, verify_path};
use midnight_curves::{
    ff_ext::{ExtensionField, WithExtension},
    fft::{best_fft, compute_twiddles, fft_dif_pruned},
};
use rayon::prelude::*;
#[cfg(feature = "dev-curves")]
use {crate::transcript::PoseidonGoldilocks, midnight_curves::goldilocks::Goldilocks};

use crate::{
    poly::{
        Coeff, Error, EvaluationDomain, ExtendedLagrangeCoeff, Polynomial, PolynomialBasis,
        PolynomialRepresentation, ProverQuery, VerifierQuery,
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
pub struct FriPCS<const LOG_BLOWUP: u32 = 1, H = Blake2bState>(PhantomData<H>);

impl<const LOG_BLOWUP: u32, H> FriPCS<LOG_BLOWUP, H> {
    /// The conjectured security of the low-degree test, in bits.
    pub const SECURITY_BITS: usize = 100;

    /// The number of FRI queries, the least with
    /// `NUM_QUERIES · LOG_BLOWUP ≥ SECURITY_BITS`.
    pub const NUM_QUERIES: usize = Self::SECURITY_BITS.div_ceil(LOG_BLOWUP as usize);
}

/// The parameters of the [FRI scheme](self): the `k` they were generated for.
#[derive(Clone, Debug)]
pub struct FriParams {
    pub(crate) k: u32,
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
    pub(crate) root: Digest,
    pub(crate) labels: Vec<PolynomialLabel>,
}

impl FriCommitment {
    /// The commitment of Merkle root `root` to the polynomials of `labels`.
    pub fn new(root: Digest, labels: Vec<PolynomialLabel>) -> Self {
        FriCommitment { root, labels }
    }

    /// The Merkle root.
    pub fn root(&self) -> &Digest {
        &self.root
    }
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

/// A commitment is absorbed as the elements of its root, which must be
/// canonical.
#[cfg(feature = "dev-curves")]
impl Hashable<PoseidonGoldilocks> for FriCommitment {
    fn to_input(&self) -> Vec<Goldilocks> {
        merkle::digest_elements(&self.root).to_vec()
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.root.to_vec()
    }

    fn read(buffer: &mut impl Read) -> io::Result<Self> {
        let commitment = <Self as ProcessedSerdeObject>::read(buffer, SerdeFormat::Processed)?;
        match commitment.root.chunks(8).all(|c| Goldilocks::decode(c).is_some()) {
            true => Ok(commitment),
            false => Err(io::Error::other("Invalid Merkle digest encoding in proof")),
        }
    }
}

pub(crate) fn write_digest<T>(transcript: &mut T, root: Digest) -> io::Result<()>
where
    FriCommitment: Hashable<T::Hash>,
    T: Transcript,
{
    transcript.write(&FriCommitment {
        root,
        labels: vec![],
    })
}

pub(crate) fn read_digest<T>(transcript: &mut T) -> io::Result<Digest>
where
    FriCommitment: Hashable<T::Hash>,
    T: Transcript,
{
    Ok(transcript.read::<FriCommitment>()?.root)
}

/// `i` with its `bits` lowest bits reversed, for `i < 2^bits`.
pub(crate) fn bit_reverse(i: usize, bits: u32) -> usize {
    match bits {
        0 => 0,
        _ => i.reverse_bits() >> (usize::BITS - bits),
    }
}

/// A primitive `2^log_n`-th root of unity.
pub(crate) fn root_of_unity<F: PrimeField>(log_n: u32) -> F {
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
pub(crate) fn coefficients<F: PrimeField, B: PolynomialRepresentation>(
    poly: &Polynomial<F, B>,
) -> Vec<F> {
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

/// The twiddles of the FFTs of size `2^log_n`, as [`lde`] takes them.
pub(crate) fn twiddles<F: PrimeField>(log_n: u32) -> Vec<F> {
    compute_twiddles(&root_of_unity::<F>(log_n), log_n)
}

/// The evaluations of the polynomial of coefficients `coeffs` on the coset
/// `g·⟨ω⟩` of size `2^log_n`, in bit-reversed order, given the
/// [`twiddles`] of size `2^log_n`.
pub(crate) fn lde<F: PrimeField>(coeffs: &[F], log_n: u32, twiddles: &[F]) -> Vec<F> {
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
    fft_dif_pruned(&mut values, twiddles, coeffs.len());
    values
}

/// The values of leaf `j` of the tree of `columns` with `width` rows per leaf:
/// the rows `width·j` to `width·(j + 1) - 1`, each row in column order.
pub(crate) fn leaf_values<F: Copy>(columns: &[Vec<F>], j: usize, width: usize) -> Vec<F> {
    let rows = width * j..width * (j + 1);
    rows.flat_map(|row| columns.iter().map(move |c| c[row])).collect()
}

/// The digest of a leaf holding `values`, through their coordinates over `F`.
pub(crate) fn hash_values<F, E, H>(values: &[E]) -> Digest
where
    F: Field,
    E: ExtensionField<F>,
    H: MerkleHash<F>,
{
    let coords = values.iter().flat_map(|v| (0..E::DEGREE).map(|i| v.coord(i)));
    H::hash_leaf(&coords.collect::<Vec<_>>())
}

/// The digests, as in [`hash_values`], of leaves holding `rows`, all of the
/// same length.
pub(crate) fn hash_rows<F, E, H>(rows: &[Vec<E>]) -> Vec<Digest>
where
    F: Field,
    E: ExtensionField<F>,
    H: MerkleHash<F>,
{
    let coords =
        |row: &Vec<E>| row.iter().flat_map(|v| (0..E::DEGREE).map(|i| v.coord(i))).collect();
    H::hash_leaves(&rows.iter().map(coords).collect::<Vec<_>>())
}

/// The Merkle tree of `columns`, with `width` rows per leaf.
pub(crate) fn merkle_tree<F, E, H>(columns: &[Vec<E>], width: usize) -> MerkleTree
where
    F: Field,
    E: ExtensionField<F> + Send + Sync,
    H: MerkleHash<F>,
{
    let num_leaves = columns[0].len() / width;
    let leaves = (0..num_leaves.div_ceil(BATCH)).into_par_iter().map(|b| {
        let coords = (b * BATCH..num_leaves.min((b + 1) * BATCH)).map(|j| {
            let values = leaf_values(columns, j, width);
            values.iter().flat_map(|v| (0..E::DEGREE).map(|i| v.coord(i))).collect()
        });
        H::hash_leaves(&coords.collect::<Vec<_>>())
    });
    MerkleTree::new::<F, H>(leaves.collect::<Vec<_>>().concat())
}

/// The evaluations of the committed polynomials of a group, and their tree.
pub(crate) struct CommittedGroup<F> {
    pub(crate) ldes: Vec<Vec<F>>,
    pub(crate) tree: MerkleTree,
}

/// The groups committed most recently, by [`fingerprint`], the most recent
/// last, so that an opening reuses the evaluations and tree of its groups.
#[allow(clippy::type_complexity)]
static COMMITTED: Mutex<Vec<(u64, Arc<dyn Any + Send + Sync>)>> = Mutex::new(vec![]);

/// The number of groups kept in [`COMMITTED`].
const COMMITTED_CAPACITY: usize = 8;

/// A digest of the commitment of `coeffs` with `H`, on a domain of size
/// `2^log_n`, with `width` rows per leaf.
fn fingerprint<F: PrimeField, H: MerkleHash<F>>(coeffs: &[&[F]], log_n: u32, width: usize) -> u64 {
    let columns: Vec<u64> = (coeffs.par_iter())
        .map(|c| {
            let mut hasher = DefaultHasher::new();
            c.iter().for_each(|x| hasher.write(x.to_repr().as_ref()));
            hasher.finish()
        })
        .collect();
    let mut hasher = DefaultHasher::new();
    (TypeId::of::<(F, H)>(), log_n, width, columns).hash(&mut hasher);
    hasher.finish()
}

/// The group of [`COMMITTED`] of fingerprint `key`, if any.
fn cached_group<F: PrimeField>(key: u64) -> Option<Arc<CommittedGroup<F>>> {
    let mut cache = COMMITTED.lock().unwrap();
    let i = cache.iter().position(|(k, _)| *k == key)?;
    let entry = cache.remove(i);
    cache.push(entry.clone());
    entry.1.downcast::<CommittedGroup<F>>().ok()
}

/// The evaluations, for [`PolynomialCommitmentScheme::extended_evaluations`],
/// of `polynomials` taken from their [`COMMITTED`] group, committed on a domain
/// of size `2^(k + log_blowup)` with `width` rows per leaf.
pub(crate) fn extended_evaluations<F: PrimeField, H: MerkleHash<F>>(
    domain: &EvaluationDomain<F>,
    polynomials: &[Polynomial<F, Coeff>],
    log_blowup: u32,
    width: usize,
) -> Option<Vec<Polynomial<F, ExtendedLagrangeCoeff>>> {
    debug_assert_eq!(domain.g_coset, F::MULTIPLICATIVE_GENERATOR);
    let log_n = domain.k() + log_blowup;
    let extended_k = domain.extended_k();
    if extended_k > log_n {
        return None;
    }
    let coeffs: Vec<_> = polynomials.iter().map(|p| &p.values[..]).collect();
    let group = cached_group::<F>(fingerprint::<F, H>(&coeffs, log_n, width))?;
    // The first `2^extended_k` values of an LDE, in bit-reversed order, are
    // those on the extended coset, in bit-reversed order.
    let evaluations = group.ldes.par_iter().map(|lde| Polynomial {
        values: (0..1 << extended_k).map(|i| lde[bit_reverse(i, extended_k)]).collect(),
        _marker: PhantomData,
    });
    Some(evaluations.collect())
}

/// The evaluations and tree of the group of polynomials of coefficients
/// `coeffs`, as in [`commit`], computed again only if they are not among the
/// most recent ones.
pub(crate) fn commit_group<F: PrimeField, H: MerkleHash<F>>(
    coeffs: &[&[F]],
    log_n: u32,
    width: usize,
) -> Arc<CommittedGroup<F>> {
    let key = fingerprint::<F, H>(coeffs, log_n, width);
    if let Some(group) = cached_group(key) {
        return group;
    }
    let twiddles = twiddles(log_n);
    let ldes: Vec<_> = coeffs.par_iter().map(|c| lde(c, log_n, &twiddles)).collect();
    let tree = merkle_tree::<F, F, H>(&ldes, width);
    let group = Arc::new(CommittedGroup { ldes, tree });
    let mut cache = COMMITTED.lock().unwrap();
    cache.push((key, group.clone()));
    if cache.len() > COMMITTED_CAPACITY {
        cache.remove(0);
    }
    group
}

/// The evaluations, as in [`lde`], of the polynomial over `E` of coefficients
/// `coeffs`, computed through those of its coordinates.
pub(crate) fn lde_ext<F: PrimeField, E: ExtensionField<F>>(coeffs: &[E], log_n: u32) -> Vec<E> {
    let twiddles = twiddles(log_n);
    let coords: Vec<_> = (0..E::DEGREE)
        .into_par_iter()
        .map(|i| {
            let coords: Vec<_> = coeffs.iter().map(|c| c.coord(i)).collect();
            lde(&coords, log_n, &twiddles)
        })
        .collect();
    let basis = basis::<F, E>();
    (0..1 << log_n)
        .into_par_iter()
        .map(|t| basis.iter().zip(&coords).map(|(e, c)| *e * c[t]).sum())
        .collect()
}

/// The basis `e_0, ..., e_{D-1}` of `E` over `F`.
pub(crate) fn basis<F: Field, E: ExtensionField<F>>() -> Vec<E> {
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
pub(crate) fn sample_index<F, T>(transcript: &mut T, bits: u32) -> usize
where
    F: PrimeField + TranscriptField<T::Hash>,
    T: Transcript,
{
    let challenge: F = transcript.squeeze_challenge();
    let repr = challenge.to_repr();
    let bytes: [u8; 8] = repr.as_ref()[..8].try_into().unwrap();
    (u64::from_le_bytes(bytes) as usize) & ((1 << bits) - 1)
}

/// Commits to `polynomials` through their evaluations on a domain
/// `2^log_blowup` times larger than their degree bound, with `width` rows per
/// leaf.
pub(crate) fn commit<F, B, H>(
    params: &FriParams,
    polynomials: &[&Polynomial<F, B>],
    labels: &[PolynomialLabel],
    log_blowup: u32,
    width: usize,
) -> FriCommitment
where
    F: PrimeField,
    B: PolynomialRepresentation,
    H: MerkleHash<F>,
{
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
    let group = commit_group::<F, H>(&coeffs, k + log_blowup, width);
    FriCommitment {
        root: group.tree.root(),
        labels: labels.to_vec(),
    }
}

pub(crate) fn read_commitment<T>(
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

pub(crate) fn write_commitment<T>(transcript: &mut T, commitment: &FriCommitment) -> io::Result<()>
where
    FriCommitment: Hashable<T::Hash>,
    T: Transcript,
{
    match commitment.labels.is_empty() {
        true => Ok(()),
        false => transcript.write(commitment),
    }
}

pub(crate) fn deserialize_commitment<R: Read>(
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

/// The coefficients of the polynomials of every group.
pub(crate) type Groups<'com, F> = Vec<Vec<&'com [F]>>;

/// The coefficients of the polynomials of the groups of `queries`, in the
/// order of their labels, which the verifier can reproduce from the
/// commitments, and the log of their common length.
pub(crate) fn prover_groups<'com, F: WithExtension>(
    queries: &[ProverQuery<'com, F>],
) -> Result<(Groups<'com, F>, u32), Error> {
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
    let coeffs = groups.into_values().map(|polys| polys.iter().map(|p| &p[..]).collect());
    Ok((coeffs.collect(), n.trailing_zeros()))
}

/// Queries grouped by the polynomial they open, and polynomials grouped by the
/// set of points they are opened at.
#[derive(Debug)]
pub struct OpeningSets<Z> {
    /// The distinct points, in the order of their first query.
    pub points: Vec<Z>,
    /// Every set of points, by increasing index in `points`, and for every
    /// polynomial opened at exactly those points, its queries at them, in the
    /// same order. Sets and polynomials are in the order of their first query.
    pub sets: Vec<(Vec<usize>, Vec<Vec<usize>>)>,
}

/// The [`OpeningSets`] of the queries of polynomial `key_j` at `point_j`, for
/// `(key_j, point_j)` in `queries`.
pub fn opening_sets<K: PartialEq, Z: PartialEq>(
    queries: impl IntoIterator<Item = (K, Z)>,
) -> OpeningSets<Z> {
    let mut points: Vec<Z> = vec![];
    let mut polys: Vec<(K, Vec<(usize, usize)>)> = vec![];
    for (j, (key, point)) in queries.into_iter().enumerate() {
        let p = points.iter().position(|z| *z == point).unwrap_or_else(|| {
            points.push(point);
            points.len() - 1
        });
        match polys.iter_mut().find(|(k, _)| *k == key) {
            Some((_, at)) => at.push((p, j)),
            None => polys.push((key, vec![(p, j)])),
        }
    }
    let mut sets: Vec<(Vec<usize>, Vec<Vec<usize>>)> = vec![];
    for (_, mut at) in polys {
        at.sort_unstable();
        let (set, queries): (Vec<_>, Vec<_>) = at.into_iter().unzip();
        match sets.iter_mut().find(|(s, _)| *s == set) {
            Some((_, polys)) => polys.push(queries),
            None => sets.push((set, vec![queries])),
        }
    }
    OpeningSets { points, sets }
}

/// The coefficients of `Σ_S Σ_{j ∈ S} α^j (f_j(X) - L_j(X)) / Z_S(X)` over the
/// [`opening_sets`] `S` of the queries, where `L_j` interpolates `f_j` on the
/// points of `S`, `Z_S` vanishes on them, and `j` counts the polynomials of
/// every set in turn, downwards within a set. All polynomials have length `n`.
pub(crate) fn deep_quotient<F: WithExtension>(
    queries: &[ProverQuery<F>],
    alpha: F::Ext,
    n: usize,
) -> Vec<F::Ext> {
    let OpeningSets { points, sets } =
        opening_sets(queries.iter().map(|q| ((q.group_labels, &q.label), q.point)));
    let mut alphas = powers(alpha);
    let mut quotient = vec![F::Ext::ZERO; n];
    for (set, polys) in &sets {
        let set_alphas: Vec<_> = alphas.by_ref().take(polys.len()).collect();
        let terms: Vec<_> = (polys.iter().zip(set_alphas.into_iter().rev()))
            .map(|(qs, alpha_j)| (alpha_j, queries[qs[0]].poly().values.as_slice()))
            .collect();
        let mut numerator = vec![F::Ext::ZERO; n];
        numerator.par_chunks_mut(1 << 10).enumerate().for_each(|(i, chunk)| {
            for (alpha_j, poly) in &terms {
                let coeffs = &poly[i << 10..];
                chunk.iter_mut().zip(coeffs).for_each(|(a, c)| *a += *alpha_j * *c);
            }
        });
        // The divisions by `X - z`, each exact once the remainder is dropped,
        // give `(N - L) / Z_S` for the interpolation `L` of `N` on `S`.
        for p in set {
            numerator = kate_division(&numerator, points[*p]);
        }
        quotient.par_iter_mut().zip(numerator.par_iter()).for_each(|(a, b)| *a += *b);
    }
    quotient
}

/// The polynomials of an opening set of [`DeepQuotient`]: the points, the
/// `(group, column)` of every polynomial with its power of `α`, and the
/// divided differences `c_i = N[z_0, ..., z_i]` of the evaluations of
/// `N = Σ_j α^j f_j` at the points `z_i`.
struct DeepSet<F: WithExtension> {
    points: Vec<F::Ext>,
    polys: Vec<((usize, usize), F::Ext)>,
    differences: Vec<F::Ext>,
}

/// The verifier's view of the quotient of [`deep_quotient`].
pub(crate) struct DeepQuotient<'com, F: WithExtension> {
    /// The queried commitments, in the order of the prover.
    pub(crate) groups: Vec<&'com FriCommitment>,
    sets: Vec<DeepSet<F>>,
}

impl<'com, F: WithExtension> DeepQuotient<'com, F> {
    pub(crate) fn new<PCS>(
        queries: &[VerifierQuery<'com, F, PCS>],
        alpha: F::Ext,
    ) -> Result<Self, Error>
    where
        PCS: PolynomialCommitmentScheme<F, Commitment = FriCommitment>,
    {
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
        let OpeningSets { points, sets } =
            opening_sets(positions.iter().zip(queries).map(|(pos, q)| (*pos, q.point)));
        let mut alphas = powers(alpha);
        let sets = (sets.into_iter())
            .map(|(set, polys)| {
                let points: Vec<_> = set.iter().map(|p| points[*p]).collect();
                let set_alphas: Vec<_> = alphas.by_ref().take(polys.len()).collect();
                let polys: Vec<_> = polys.iter().zip(set_alphas.into_iter().rev()).collect();
                let mut differences: Vec<F::Ext> = (0..points.len())
                    .map(|i| polys.iter().map(|(qs, alpha_j)| *alpha_j * queries[qs[i]].eval).sum())
                    .collect();
                for k in 1..points.len() {
                    for i in (k..points.len()).rev() {
                        let d: F::Ext = Option::from((points[i] - points[i - k]).invert())?;
                        differences[i] = (differences[i] - differences[i - 1]) * d;
                    }
                }
                let polys = polys.iter().map(|(qs, alpha_j)| (positions[qs[0]], *alpha_j));
                Some(DeepSet {
                    points,
                    polys: polys.collect(),
                    differences,
                })
            })
            .collect::<Option<_>>()
            .ok_or(Error::OpeningError)?;
        Ok(DeepQuotient {
            groups: groups.into_values().collect(),
            sets,
        })
    }

    /// The quotient at `x`, where `value(group, column)` is the committed
    /// polynomial `column` of `group` at `x`, or `None` if `x` is a queried
    /// point.
    pub(crate) fn eval(&self, x: F, value: impl Fn(usize, usize) -> F) -> Option<F::Ext> {
        let x = F::Ext::from(x);
        let mut sum = F::Ext::ZERO;
        for set in &self.sets {
            // `N[x, z_0, ..., z_i] = (N[x, z_0, ..., z_{i-1}] - c_i) / (x - z_i)`.
            let mut q: F::Ext = (set.polys.iter())
                .map(|((group, column), alpha_j)| *alpha_j * F::Ext::from(value(*group, *column)))
                .sum();
            for (z, c) in set.points.iter().zip(&set.differences) {
                q = (q - c) * Option::<F::Ext>::from((x - z).invert())?;
            }
            sum += q;
        }
        Some(sum)
    }
}

impl<F, const LOG_BLOWUP: u32, H> PolynomialCommitmentScheme<F> for FriPCS<LOG_BLOWUP, H>
where
    F: WithExtension + FieldEncoding,
    F::Ext: FieldEncoding,
    H: MerkleHash<F>,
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
        commit::<F, B, H>(params, polynomials, labels, LOG_BLOWUP, 2)
    }

    fn extended_evaluations(
        domain: &EvaluationDomain<F>,
        polynomials: &[Polynomial<F, Coeff>],
    ) -> Option<Vec<Polynomial<F, ExtendedLagrangeCoeff>>> {
        extended_evaluations::<F, H>(domain, polynomials, LOG_BLOWUP, 2)
    }

    fn read_commitment<T>(
        transcript: &mut T,
        labels: &[PolynomialLabel],
    ) -> io::Result<FriCommitment>
    where
        FriCommitment: Hashable<T::Hash>,
        T: Transcript,
    {
        read_commitment(transcript, labels)
    }

    fn write_commitment<T>(transcript: &mut T, commitment: &FriCommitment) -> io::Result<()>
    where
        FriCommitment: Hashable<T::Hash>,
        T: Transcript,
    {
        write_commitment(transcript, commitment)
    }

    fn deserialize_commitment<R: Read>(
        reader: &mut R,
        format: SerdeFormat,
        labels: &[PolynomialLabel],
    ) -> io::Result<FriCommitment> {
        deserialize_commitment(reader, format, labels)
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
        let (groups, k) = prover_groups(queries)?;
        let log_n = k + LOG_BLOWUP;
        let committed: Vec<_> = groups.iter().map(|g| commit_group::<F, H>(g, log_n, 2)).collect();

        let alpha: F::Ext = transcript.squeeze_challenge();
        let mut layer = lde_ext::<F, F::Ext>(&deep_quotient(queries, alpha, 1 << k), log_n);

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
                let tree = merkle_tree::<F, F::Ext, H>(std::slice::from_ref(&layer), 2);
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
                for v in leaf_values(&group.ldes, i, 2) {
                    transcript.write(&v).map_err(io_err)?;
                }
                for d in group.tree.path(i) {
                    write_digest(transcript, d).map_err(io_err)?;
                }
            }
            for (r, (layer, tree)) in layers.iter().enumerate() {
                let i = i >> (r + 1);
                for v in leaf_values(std::slice::from_ref(layer), i, 2) {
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

        let alpha: F::Ext = transcript.squeeze_challenge();
        let quotient = DeepQuotient::new(queries, alpha)?;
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
            for commitment in &quotient.groups {
                let values = (0..2 * commitment.labels.len())
                    .map(|_| transcript.read::<F>())
                    .collect::<io::Result<Vec<_>>>()
                    .map_err(io_err)?;
                let path: Vec<_> = (0..log_n - 1)
                    .map(|_| read_digest(transcript))
                    .collect::<io::Result<_>>()
                    .map_err(io_err)?;
                let leaf = hash_values::<F, F, H>(&values);
                if !verify_path::<F, H>(&commitment.root, i, leaf, &path) {
                    return Err(Error::OpeningError);
                }
                opened.push(values);
            }

            // The quotient at `x` and `-x`.
            let mut x =
                F::MULTIPLICATIVE_GENERATOR * omega.pow_vartime([bit_reverse(i, log_n - 1) as u64]);
            let quotient_at = |x: F, row: usize| {
                quotient.eval(x, |g, c| {
                    let width = opened[g].len() / 2;
                    opened[g][row * width + c]
                })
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
                    let leaf = hash_values::<F, F::Ext, H>(&values);
                    if !verify_path::<F, H>(&roots[r], index >> 1, leaf, &path)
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
        transcript::{CircuitTranscript, TranscriptHash},
        utils::arithmetic::eval_polynomial,
    };

    /// Opens two groups, one committed in Lagrange form, at two points, and
    /// checks that the proof verifies, and that a wrong evaluation or an
    /// altered byte of the proof is rejected.
    fn roundtrip<F, H, const LOG_BLOWUP: u32>()
    where
        F: WithExtension + FieldEncoding + TranscriptField<H> + Hash + Ord,
        F::Ext: FieldEncoding + TranscriptField<H>,
        H: TranscriptHash + MerkleHash<F>,
        FriCommitment: Hashable<H>,
    {
        let k = 4;
        let params = <FriPCS<LOG_BLOWUP, H> as PolynomialCommitmentScheme<F>>::gen_params(k);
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

        let commitment_a = FriPCS::<LOG_BLOWUP, H>::commit_many(
            &params,
            &polys_a.iter().collect::<Vec<_>>(),
            &labels_a,
        );
        let commitment_b = FriPCS::<LOG_BLOWUP, H>::commit_many(&params, &[&lagrange_b], &labels_b);

        let [x, y] = [(); 2].map(|_| F::Ext::random(OsRng));
        let opened = [
            (&labels_a[..], &polys_a[..], 0, x),
            (&labels_a[..], &polys_a[..], 1, x),
            (&labels_b[..], &polys_b[..], 0, x),
            (&labels_a[..], &polys_a[..], 0, y),
        ];
        let evals: Vec<F::Ext> =
            opened.iter().map(|(_, polys, i, z)| eval_polynomial(&polys[*i], *z)).collect();

        let mut transcript = CircuitTranscript::<H>::init();
        let queries: Vec<_> = (opened.iter())
            .map(|(labels, polys, i, z)| ProverQuery::new(labels, polys, *z, labels[*i].clone()))
            .collect();
        FriPCS::<LOG_BLOWUP, H>::multi_open(&params, &queries, &mut transcript).unwrap();
        let proof = transcript.finalize();

        let verify = |proof: &[u8], evals: &[F::Ext]| {
            let commitments = [&commitment_a, &commitment_a, &commitment_b, &commitment_a];
            let queries: Vec<_> = (opened.iter().zip(commitments).zip(evals))
                .map(|(((labels, _, i, z), c), e)| {
                    VerifierQuery::<F, FriPCS<LOG_BLOWUP, H>>::new(*z, c, labels[*i].clone(), *e)
                })
                .collect();
            let mut transcript = CircuitTranscript::<H>::init_from_bytes(proof);
            FriPCS::<LOG_BLOWUP, H>::multi_prepare(k, &queries, &mut transcript).is_ok()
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
        roundtrip::<midnight_curves::Fq, Blake2bState, 1>();
    }

    #[cfg(feature = "dev-curves")]
    #[test]
    fn test_roundtrip_goldilocks() {
        roundtrip::<midnight_curves::goldilocks::Goldilocks, Blake2bState, 1>();
        roundtrip::<midnight_curves::goldilocks::Goldilocks, Blake2bState, 2>();
        roundtrip::<midnight_curves::goldilocks::Goldilocks, Blake2bState, 3>();
        roundtrip::<midnight_curves::goldilocks::Goldilocks, PoseidonGoldilocks, 1>();
    }
}
