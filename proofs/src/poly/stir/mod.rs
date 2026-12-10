//! The STIR polynomial commitment scheme, without zero knowledge.
//!
//! Commitments are as in [FRI](crate::poly::fri), with one row per leaf: the
//! Merkle root of the evaluations of a group of polynomials of degree below
//! `n = 2^k` on the coset `L_0 = g·⟨ω⟩` of size `2^LOG_BLOWUP · n`, in
//! bit-reversed order, where `g` is the multiplicative generator of `F`.
//!
//! The openings are batched, as in FRI, into a polynomial `f_0` of degree below
//! `n`, whose evaluations on `L_0` are committed with `K = 2^LOG_FOLDING`
//! values per leaf: those at the `K`-th roots of a point of `L_0^K`. Round `i`
//! then:
//! - folds `f_i(X) = Σ_{t<K} X^t f_{i,t}(X^K)` into `g_i = Σ_t β^t f_{i,t}`,
//!   for a random `β`;
//! - commits to the evaluations of `g_i` on the coset `L_{i+1}` of half the
//!   size of `L_i`, and evaluates `g_i` at a random point;
//! - after a proof of work, opens `f_i` at random leaves, from which the
//!   verifier computes `g_i` at their points of `L_i^K`;
//! - defines `f_{i+1}` as the quotient of `g_i` by the vanishing polynomial of
//!   the `e` points where the verifier knows it, times `Σ_{l ≤ e} (r X)^l` for
//!   a random `r`, so that its degree bound is that of `g_i`.
//!
//! The verifier evaluates `f_{i+1}` on `L_{i+1}` from the evaluations of `g_i`.
//! The last fold is sent in clear, and checked at random leaves.
//!
//! Every opening of `f_0` also opens the committed groups at a random point of
//! the leaf, where the verifier computes `f_0` from them: the proof omits that
//! evaluation of `f_0`.
//!
//! **This scheme does not hide the committed polynomials**.

use std::{
    hash::Hash,
    io::{self, Read},
    marker::PhantomData,
};

use blake2b_simd::State as Blake2bState;
use ff::{BatchInvert, Field, PrimeField};
use midnight_curves::ff_ext::{ExtensionField, WithExtension};
use rayon::prelude::*;

use crate::{
    poly::{
        Coeff, Error, EvaluationDomain, ExtendedLagrangeCoeff, Polynomial,
        PolynomialRepresentation, ProverQuery, VerifierQuery,
        commitment::PolynomialCommitmentScheme,
        fri::{
            self, DeepQuotient, FriCommitment, FriGuard, FriParams, bit_reverse, commit,
            commit_group, deep_quotient, deserialize_commitment, hash_rows, lde_ext, leaf_values,
            merkle::{BATCH, Digest, MerkleHash, verify_multi_path},
            merkle_tree, prover_groups, read_commitment, read_digest, root_of_unity, sample_index,
            write_commitment, write_digest,
        },
        query::PolynomialLabel,
    },
    transcript::{FieldEncoding, Hashable, Transcript, TranscriptField},
    utils::{
        arithmetic::{divide_by_roots, powers},
        helpers::SerdeFormat,
    },
};

/// The [STIR scheme](self), at initial rate `2^-LOG_BLOWUP`, folding by
/// `2^LOG_FOLDING` in every round, with proofs of work of `POW_BITS` bits.
#[derive(Clone, Debug)]
pub struct StirPCS<
    const LOG_BLOWUP: u32 = 1,
    const LOG_FOLDING: u32 = 4,
    const POW_BITS: u32 = 16,
    H = Blake2bState,
>(PhantomData<H>);

impl<const LOG_BLOWUP: u32, const LOG_FOLDING: u32, const POW_BITS: u32, H>
    StirPCS<LOG_BLOWUP, LOG_FOLDING, POW_BITS, H>
{
    /// The conjectured security of the low-degree test, in bits.
    pub const SECURITY_BITS: u32 = 100;

    /// The log of the degree bound at or below which a fold is sent in clear.
    pub const FINAL_LOG_DEGREE: u32 = 8;

    /// The log of the number of nodes of the cap that the openings of a
    /// Merkle tree of depth `depth` determine.
    pub fn log_cap(depth: u32) -> u32 {
        depth.min(3)
    }

    /// The number of rounds committing to a fold, for `f_0` of degree below
    /// `2^k`.
    pub fn num_rounds(k: u32) -> u32 {
        (k.saturating_sub(Self::FINAL_LOG_DEGREE).div_ceil(LOG_FOLDING)).saturating_sub(1)
    }

    /// The number of leaves opened in round `i`, the least `t` with
    /// `t · log(1/ρ_i) + POW_BITS ≥ SECURITY_BITS` for the rate `ρ_i` of
    /// `f_i`.
    pub fn num_queries(i: u32) -> usize {
        let log_inv_rate = LOG_BLOWUP + i * (LOG_FOLDING - 1);
        Self::SECURITY_BITS.saturating_sub(POW_BITS).div_ceil(log_inv_rate) as usize
    }

    /// The proof-of-work bits of round `i`, at most `POW_BITS`: the least `b`
    /// with `num_queries(i) · log(1/ρ_i) + b ≥ SECURITY_BITS`.
    pub fn pow_bits(i: u32) -> u32 {
        let log_inv_rate = LOG_BLOWUP + i * (LOG_FOLDING - 1);
        Self::SECURITY_BITS.saturating_sub(Self::num_queries(i) as u32 * log_inv_rate)
    }
}

/// The point at position `pos` of the coset `shift·⟨ω⟩` of size `2^log_n`, in
/// bit-reversed order.
fn point<F: PrimeField>(shift: F, log_n: u32, pos: usize) -> F {
    shift * root_of_unity::<F>(log_n).pow_vartime([bit_reverse(pos, log_n) as u64])
}

/// The point of the coset `L^K` whose `K`-th roots are at leaf `leaf` of the
/// coset `L = g·⟨ω⟩` of size `2^log_n`.
fn leaf_point<F: PrimeField>(log_n: u32, log_arity: u32, leaf: usize) -> F {
    let shift = F::MULTIPLICATIVE_GENERATOR.pow_vartime([1 << log_arity]);
    point(shift, log_n - log_arity, leaf)
}

/// The fold `Σ_t β^t f_t`, where `f(X) = Σ_{t<K} X^t f_t(X^K)`.
fn fold_coeffs<E: Field>(coeffs: &[E], beta: E, arity: usize) -> Vec<E> {
    let betas: Vec<E> = powers(beta).take(arity).collect();
    let chunks = coeffs.par_chunks(arity);
    chunks.map(|c| c.iter().zip(&betas).map(|(c, b)| *c * b).sum()).collect()
}

/// The fold of [`fold_coeffs`] at the point of [`leaf_point`], from the values
/// of `f` at the leaf of the coset `g·⟨ω⟩` of size `2^log_n`.
fn fold_leaf<F, E>(mut values: Vec<E>, mut beta: E, mut log_n: u32, leaf: usize) -> E
where
    F: PrimeField,
    E: Field + From<F>,
{
    let mut shift = F::MULTIPLICATIVE_GENERATOR;
    let mut first = leaf * values.len();
    while values.len() > 1 {
        values = (0..values.len() / 2)
            .map(|s| {
                let (a, b) = (values[2 * s], values[2 * s + 1]);
                let x_inv = point(shift, log_n, first + 2 * s).invert().unwrap();
                ((a + b) + beta * (a - b) * E::from(x_inv)) * E::from(F::TWO_INV)
            })
            .collect();
        first /= 2;
        shift = shift.square();
        beta = beta.square();
        log_n -= 1;
    }
    values[0]
}

fn eval<E: Field>(coeffs: &[E], x: E) -> E {
    coeffs.iter().rev().fold(E::ZERO, |acc, c| acc * x + c)
}

/// The coefficients of `poly · Σ_{l ≤ e} (r X)^l`, of length `len`.
fn degree_correct<E: Field>(poly: &[E], r: E, e: usize, len: usize) -> Vec<E> {
    let r_last = r.pow_vartime([e as u64 + 1]);
    let coeff = |m: usize| poly.get(m).copied().unwrap_or(E::ZERO);
    let mut acc = E::ZERO;
    (0..len)
        .map(|m| {
            acc = acc * r + coeff(m);
            if m > e {
                acc -= r_last * coeff(m - e - 1);
            }
            acc
        })
        .collect()
}

/// The verifier's view of `f_{i+1}`, from the evaluations of `g_i`, the
/// values of `g_i` at `points`, and the degree-correction randomness.
struct Quotient<E> {
    points: Vec<E>,
    /// The values at `points`, divided by `Π_{b ≠ a} (a - b)` at every point
    /// `a`.
    weighted: Vec<E>,
    r: E,
}

impl<E: Field> Quotient<E> {
    /// `None` if `points` are not distinct.
    fn new(points: Vec<E>, values: Vec<E>, r: E) -> Option<Self> {
        let mut weights: Vec<E> = (points.iter().enumerate())
            .map(|(i, a)| {
                (points.iter().enumerate())
                    .filter(|(j, _)| *j != i)
                    .map(|(_, b)| *a - b)
                    .product()
            })
            .collect();
        if weights.iter().any(|w| bool::from(w.is_zero())) {
            return None;
        }
        weights.iter_mut().batch_invert();
        let weighted = values.iter().zip(&weights).map(|(v, w)| *v * w).collect();
        Some(Quotient {
            points,
            weighted,
            r,
        })
    }

    /// `f_{i+1}(x)`, for the value `g_i(x)`, or `None` if `x` is one of the
    /// points.
    fn eval(&self, x: E, value: E) -> Option<E> {
        let mut inverses: Vec<E> = self.points.iter().map(|a| x - a).collect();
        if inverses.iter().any(|d| bool::from(d.is_zero())) {
            return None;
        }
        inverses.iter_mut().batch_invert();
        let vanishing_inv: E = inverses.iter().product();
        let interpolant: E = inverses.iter().zip(&self.weighted).map(|(i, w)| *i * w).sum();
        let e = self.points.len() as u64;
        let rx = self.r * x;
        let correction = match Option::<E>::from((E::ONE - rx).invert()) {
            Some(inv) => (E::ONE - rx.pow_vartime([e + 1])) * inv,
            None => (0..=e).map(|_| E::ONE).sum(),
        };
        Some((value * vanishing_inv - interpolant) * correction)
    }
}

/// Whether `digest`, of a squeezed seed followed by a nonce, starts with a
/// 64-bit word ending with `bits` zero bits.
fn pow_valid(digest: &Digest, bits: u32) -> bool {
    u64::from_le_bytes(digest[..8].try_into().unwrap()).trailing_zeros() >= bits
}

/// Writes a nonce such that the digest of the coordinates of a squeezed seed
/// followed by the nonce passes [`pow_valid`].
fn grind<F, H, T>(transcript: &mut T, bits: u32) -> io::Result<()>
where
    F: WithExtension + TranscriptField<T::Hash>,
    F::Ext: TranscriptField<T::Hash>,
    H: MerkleHash<F>,
    T: Transcript,
{
    if bits == 0 {
        return Ok(());
    }
    let seed = transcript.squeeze_challenge::<F::Ext>();
    let seed: Vec<F> = (0..F::Ext::DEGREE).map(|i| seed.coord(i)).collect();
    let nonce = (0..u64::MAX / BATCH as u64)
        .into_par_iter()
        .find_map_any(|b| {
            let nonces = (b * BATCH as u64..(b + 1) * BATCH as u64).map(F::from);
            let leaves: Vec<Vec<F>> = nonces.map(|n| [seed.as_slice(), &[n]].concat()).collect();
            let digests = H::hash_leaves(&leaves);
            (leaves.iter().zip(digests))
                .find(|(_, digest)| pow_valid(digest, bits))
                .map(|(leaf, _)| leaf[seed.len()])
        })
        .expect("a valid nonce");
    transcript.write(&nonce)
}

/// Whether the nonce written by [`grind`] is valid.
fn verify_grind<F, H, T>(transcript: &mut T, bits: u32) -> io::Result<bool>
where
    F: WithExtension + TranscriptField<T::Hash>,
    F::Ext: TranscriptField<T::Hash>,
    H: MerkleHash<F>,
    T: Transcript,
{
    if bits == 0 {
        return Ok(true);
    }
    let seed = transcript.squeeze_challenge::<F::Ext>();
    let nonce: F = transcript.read()?;
    let mut values: Vec<F> = (0..F::Ext::DEGREE).map(|i| seed.coord(i)).collect();
    values.push(nonce);
    Ok(pow_valid(&H::hash_leaf(&values), bits))
}

/// Writes a Merkle sibling to the proof, without absorbing it: the openings
/// of the query phase are determined by the absorbed roots.
fn write_sibling<T>(transcript: &mut T, root: Digest) -> io::Result<()>
where
    FriCommitment: Hashable<T::Hash>,
    T: Transcript,
{
    let labels = vec![];
    transcript.write_unabsorbed(&FriCommitment { root, labels })
}

/// Reads a Merkle sibling written by [`write_sibling`].
fn read_sibling<T>(transcript: &mut T) -> io::Result<Digest>
where
    FriCommitment: Hashable<T::Hash>,
    T: Transcript,
{
    Ok(transcript.read_unabsorbed::<FriCommitment>()?.root)
}

/// Samples `num` positions below `2^bits`, and returns the distinct ones in
/// increasing order.
fn sample_positions<F, T>(transcript: &mut T, num: usize, bits: u32) -> Vec<usize>
where
    F: PrimeField + TranscriptField<T::Hash>,
    T: Transcript,
{
    let mut positions: Vec<_> = (0..num).map(|_| sample_index::<F, T>(transcript, bits)).collect();
    positions.sort_unstable();
    positions.dedup();
    positions
}

/// The leaves of `arity` positions holding `positions`, which are increasing.
fn leaves_of(positions: &[usize], log_arity: u32) -> Vec<usize> {
    let mut leaves: Vec<_> = positions.iter().map(|p| p >> log_arity).collect();
    leaves.dedup();
    leaves
}

impl<F, const LOG_BLOWUP: u32, const LOG_FOLDING: u32, const POW_BITS: u32, H>
    PolynomialCommitmentScheme<F> for StirPCS<LOG_BLOWUP, LOG_FOLDING, POW_BITS, H>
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
        assert!(LOG_BLOWUP > 0 && LOG_FOLDING > 0);
        assert!(k + LOG_BLOWUP <= F::S, "k is too large for the field");
        // The cosets `L_{i+1}` and `L_i^K` are disjoint if `g^(K-1)` is not of
        // order a power of two.
        let g = F::MULTIPLICATIVE_GENERATOR.pow_vartime([(1 << LOG_FOLDING) - 1]);
        assert!(
            g.pow_vartime([1 << F::S]) != F::ONE,
            "the folding factor is not supported by the field"
        );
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
        commit::<F, B, H>(params, polynomials, labels, LOG_BLOWUP, 1)
    }

    fn extended_evaluations(
        domain: &EvaluationDomain<F>,
        polynomials: &[Polynomial<F, Coeff>],
    ) -> Option<Vec<Polynomial<F, ExtendedLagrangeCoeff>>> {
        fri::extended_evaluations::<F, H>(domain, polynomials, LOG_BLOWUP, 1)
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
        let rounds = Self::num_rounds(k);
        if log_n < LOG_FOLDING + rounds {
            return Err(Error::OpeningError);
        }
        let committed: Vec<_> = groups.iter().map(|g| commit_group::<F, H>(g, log_n, 1)).collect();
        let arity = 1 << LOG_FOLDING;
        let commit_oracle = |evals: Vec<F::Ext>| {
            let tree = merkle_tree::<F, F::Ext, H>(std::slice::from_ref(&evals), arity);
            (evals, tree)
        };

        let alpha: F::Ext = transcript.squeeze_challenge();
        let mut f = deep_quotient(queries, alpha, 1 << k);
        let mut oracle = commit_oracle(lde_ext::<F, F::Ext>(&f, log_n));
        write_digest(transcript, oracle.1.root()).map_err(io_err)?;

        for i in 0..=rounds {
            let log_n = log_n - i;
            let beta: F::Ext = transcript.squeeze_challenge();
            let g = fold_coeffs(&f, beta, arity);
            let next = if i < rounds {
                let next = commit_oracle(lde_ext::<F, F::Ext>(&g, log_n - 1));
                write_digest(transcript, next.1.root()).map_err(io_err)?;
                let r_out: F::Ext = transcript.squeeze_challenge();
                transcript.write(&eval(&g, r_out)).map_err(io_err)?;
                Some((r_out, next))
            } else {
                g.iter().try_for_each(|c| transcript.write(c)).map_err(io_err)?;
                None
            };
            grind::<F, H, T>(transcript, Self::pow_bits(i)).map_err(io_err)?;

            let positions = sample_positions::<F, T>(transcript, Self::num_queries(i), log_n);
            let leaves = leaves_of(&positions, LOG_FOLDING);
            if i == 0 {
                for group in &committed {
                    for &pos in &positions {
                        let values = leaf_values(&group.ldes, pos, 1);
                        (values.iter())
                            .try_for_each(|v| transcript.write_unabsorbed(v))
                            .map_err(io_err)?;
                    }
                    for d in group.tree.multi_path(&positions, Self::log_cap(log_n)) {
                        write_sibling(transcript, d).map_err(io_err)?;
                    }
                }
            }
            for &leaf in &leaves {
                for pos in leaf * arity..(leaf + 1) * arity {
                    if i > 0 || positions.binary_search(&pos).is_err() {
                        transcript.write_unabsorbed(&oracle.0[pos]).map_err(io_err)?;
                    }
                }
            }
            for d in oracle.1.multi_path(&leaves, Self::log_cap(log_n - LOG_FOLDING)) {
                write_sibling(transcript, d).map_err(io_err)?;
            }

            let Some((r_out, next)) = next else { break };
            let r: F::Ext = transcript.squeeze_challenge();
            let points: Vec<F::Ext> = std::iter::once(r_out)
                .chain(leaves.iter().map(|&leaf| leaf_point::<F>(log_n, LOG_FOLDING, leaf).into()))
                .collect();
            f = degree_correct(&divide_by_roots(&g, &points), r, points.len(), g.len());
            oracle = next;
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
        let rounds = Self::num_rounds(k);
        let log_n = k + LOG_BLOWUP;
        if log_n > F::S || log_n < LOG_FOLDING + rounds {
            return Err(Error::OpeningError);
        }
        let arity = 1 << LOG_FOLDING;

        let alpha: F::Ext = transcript.squeeze_challenge();
        let deep = DeepQuotient::new(queries, alpha)?;
        let mut root = read_digest(transcript).map_err(io_err)?;
        let mut quotient: Option<Quotient<F::Ext>> = None;
        let mut degree = 1usize << k;
        for i in 0..=rounds {
            let log_n = log_n - i;
            let beta: F::Ext = transcript.squeeze_challenge();
            degree = (degree >> LOG_FOLDING).max(1);
            let (next, last) = if i < rounds {
                let next_root = read_digest(transcript).map_err(io_err)?;
                let r_out: F::Ext = transcript.squeeze_challenge();
                let value: F::Ext = transcript.read().map_err(io_err)?;
                (Some((next_root, r_out, value)), vec![])
            } else {
                let last = (0..degree).map(|_| transcript.read()).collect::<io::Result<_>>();
                (None, last.map_err(io_err)?)
            };
            if !verify_grind::<F, H, T>(transcript, Self::pow_bits(i)).map_err(io_err)? {
                return Err(Error::OpeningError);
            }

            // The values of `f_i` at the opened leaves.
            let positions = sample_positions::<F, T>(transcript, Self::num_queries(i), log_n);
            let leaves = leaves_of(&positions, LOG_FOLDING);
            let mut known = vec![];
            if i == 0 {
                let mut opened = vec![];
                for commitment in &deep.groups {
                    let width = commitment.labels.len();
                    let rows = (positions.iter())
                        .map(|_| (0..width).map(|_| transcript.read_unabsorbed::<F>()).collect())
                        .collect::<io::Result<Vec<Vec<F>>>>()
                        .map_err(io_err)?;
                    let hashed = positions.iter().copied().zip(hash_rows::<F, F, H>(&rows));
                    let read = || read_sibling(transcript).ok();
                    let (root, log_cap) = (&commitment.root, Self::log_cap(log_n));
                    if !verify_multi_path::<F, H>(root, log_n, log_cap, hashed.collect(), read) {
                        return Err(Error::OpeningError);
                    }
                    opened.push(rows);
                }
                known = (positions.iter().enumerate())
                    .map(|(j, &pos)| {
                        let x = point(F::MULTIPLICATIVE_GENERATOR, log_n, pos);
                        deep.eval(x, |group, column| opened[group][j][column])
                    })
                    .collect::<Option<Vec<_>>>()
                    .ok_or(Error::OpeningError)?;
            }
            let mut values = vec![];
            for &leaf in &leaves {
                let leaf_values = (leaf * arity..(leaf + 1) * arity)
                    .map(|pos| match positions.binary_search(&pos) {
                        Ok(j) if i == 0 => Ok(known[j]),
                        _ => transcript.read_unabsorbed::<F::Ext>(),
                    })
                    .collect::<io::Result<Vec<_>>>()
                    .map_err(io_err)?;
                values.push(leaf_values);
            }
            let hashed = leaves.iter().copied().zip(hash_rows::<F, F::Ext, H>(&values));
            let read = || read_sibling(transcript).ok();
            let (depth, hashed) = (log_n - LOG_FOLDING, hashed.collect());
            if !verify_multi_path::<F, H>(&root, depth, Self::log_cap(depth), hashed, read) {
                return Err(Error::OpeningError);
            }
            if let Some(quotient) = &quotient {
                for (&leaf, values) in leaves.iter().zip(values.iter_mut()) {
                    for (t, v) in values.iter_mut().enumerate() {
                        let x = point(F::MULTIPLICATIVE_GENERATOR, log_n, leaf * arity + t);
                        *v = quotient.eval(x.into(), *v).ok_or(Error::OpeningError)?;
                    }
                }
            }

            // The fold at the points of the opened leaves.
            let folds: Vec<F::Ext> = (leaves.iter().zip(values))
                .map(|(&leaf, values)| fold_leaf::<F, F::Ext>(values, beta, log_n, leaf))
                .collect();
            let points = leaves.iter().map(|&leaf| leaf_point::<F>(log_n, LOG_FOLDING, leaf));
            match next {
                Some((next_root, r_out, value)) => {
                    let r: F::Ext = transcript.squeeze_challenge();
                    let points = std::iter::once(r_out).chain(points.map(F::Ext::from));
                    let values = std::iter::once(value).chain(folds);
                    quotient = Quotient::new(points.collect(), values.collect(), r);
                    if quotient.is_none() {
                        return Err(Error::OpeningError);
                    }
                    root = next_root;
                }
                None => {
                    if points.zip(folds).any(|(x, fold)| eval(&last, F::Ext::from(x)) != fold) {
                        return Err(Error::OpeningError);
                    }
                }
            }
        }

        transcript.assert_empty().map_err(io_err)?;
        Ok(FriGuard)
    }
}

#[cfg(test)]
mod tests {
    use blake2b_simd::State as Blake2bState;
    use rand_core::OsRng;

    use super::*;
    use crate::{
        poly::{Coeff, LagrangeCoeff, fri::coefficients},
        transcript::{CircuitTranscript, TranscriptHash},
        utils::arithmetic::eval_polynomial,
    };

    /// Opens two groups, one committed in Lagrange form, at two points, and
    /// checks that the proof verifies, and that a wrong evaluation or an
    /// altered byte of the proof is rejected.
    fn roundtrip<F, H, const LOG_BLOWUP: u32, const LOG_FOLDING: u32, const POW_BITS: u32>(k: u32)
    where
        F: WithExtension + FieldEncoding + TranscriptField<H> + Hash + Ord,
        F::Ext: FieldEncoding + TranscriptField<H>,
        H: TranscriptHash + MerkleHash<F>,
        FriCommitment: Hashable<H>,
    {
        type S<const A: u32, const B: u32, const C: u32, D> = StirPCS<A, B, C, D>;
        let params =
            <S<LOG_BLOWUP, LOG_FOLDING, POW_BITS, H> as PolynomialCommitmentScheme<F>>::gen_params(
                k,
            );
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

        let commitment_a = S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS, H>::commit_many(
            &params,
            &polys_a.iter().collect::<Vec<_>>(),
            &labels_a,
        );
        let commitment_b = S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS, H>::commit_many(
            &params,
            &[&lagrange_b],
            &labels_b,
        );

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
        S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS, H>::multi_open(&params, &queries, &mut transcript)
            .unwrap();
        let proof = transcript.finalize();

        let verify = |proof: &[u8], evals: &[F::Ext]| {
            let commitments = [&commitment_a, &commitment_a, &commitment_b, &commitment_a];
            let queries: Vec<_> = (opened.iter().zip(commitments).zip(evals))
                .map(|(((labels, _, i, z), c), e)| {
                    VerifierQuery::<F, S<LOG_BLOWUP, LOG_FOLDING, POW_BITS, H>>::new(
                        *z,
                        c,
                        labels[*i].clone(),
                        *e,
                    )
                })
                .collect();
            let mut transcript = CircuitTranscript::<H>::init_from_bytes(proof);
            S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS, H>::multi_prepare(k, &queries, &mut transcript)
                .is_ok()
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
        roundtrip::<midnight_curves::Fq, Blake2bState, 1, 4, 8>(4);
    }

    #[cfg(feature = "dev-curves")]
    #[test]
    fn test_roundtrip_goldilocks() {
        use midnight_curves::goldilocks::Goldilocks;

        use crate::transcript::PoseidonGoldilocks;
        roundtrip::<Goldilocks, Blake2bState, 1, 1, 0>(11);
        roundtrip::<Goldilocks, Blake2bState, 1, 2, 4>(12);
        roundtrip::<Goldilocks, Blake2bState, 2, 3, 8>(14);
        roundtrip::<Goldilocks, Blake2bState, 3, 4, 16>(6);
        roundtrip::<Goldilocks, PoseidonGoldilocks, 1, 2, 4>(12);
        roundtrip::<Goldilocks, PoseidonGoldilocks, 3, 4, 16>(9);
    }
}
