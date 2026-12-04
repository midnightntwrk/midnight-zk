//! This module provides common utilities, traits and structures for group,
//! field and polynomial arithmetic.

use std::{
    fmt::Debug,
    ops::{Add, Mul},
};

pub use ff::Field;
use group::{
    Curve, GroupOpsOwned, ScalarMulOwned,
    ff::{BatchInvert, PrimeField},
    prime::PrimeCurveAffine,
};
use midnight_curves::fft::compute_twiddles;
pub use midnight_curves::{CurveAffine, CurveExt};
use rayon::prelude::*;

/// This represents an element of a group with basic operations that can be
/// performed. This allows an FFT implementation (for example) to operate
/// generically over either a field or elliptic curve group.
pub trait FftGroup<Scalar: Field>:
    Copy + Send + Sync + 'static + GroupOpsOwned + ScalarMulOwned<Scalar>
{
}

impl<T, Scalar> FftGroup<Scalar> for T
where
    Scalar: Field,
    T: Copy + Send + Sync + 'static + GroupOpsOwned + ScalarMulOwned<Scalar>,
{
}

/// Convert coefficient bases group elements to lagrange basis by inverse FFT.
pub fn g_to_lagrange<C: CurveAffine>(g_affine: &[C], k: u32) -> Vec<C> {
    let n_inv = C::ScalarExt::TWO_INV.pow_vartime([k as u64, 0, 0, 0]);
    let mut omega_inv = C::ScalarExt::ROOT_OF_UNITY_INV;
    for _ in k..C::ScalarExt::S {
        omega_inv = omega_inv.square();
    }

    // The FFT operates in projective coordinates (G1Affine is not closed
    // under addition), so convert on entry and normalize back on exit.
    let mut g_proj: Vec<C::CurveExt> = g_affine.iter().map(|p| (*p).into()).collect();
    group_fft(&mut g_proj, omega_inv, k);
    parallelize(&mut g_proj, |g, _| {
        for g in g.iter_mut() {
            *g *= n_inv;
        }
    });

    let mut g_lagrange = vec![C::identity(); g_proj.len()];
    C::CurveExt::batch_normalize(&g_proj, &mut g_lagrange);
    g_lagrange
}

/// [`best_fft`](midnight_curves::fft::best_fft) over group elements, whose
/// butterflies each cost a scalar multiplication: the butterflies of every
/// layer run in parallel.
fn group_fft<G: CurveExt>(a: &mut [G], omega: G::ScalarExt, log_n: u32) {
    let twiddles = compute_twiddles(&omega, log_n);
    for k in 0..a.len() {
        let rk = k.reverse_bits().checked_shr(usize::BITS - log_n).unwrap_or(0);
        if k < rk {
            a.swap(rk, k);
        }
    }
    group_butterflies(a, 1, &twiddles);
}

/// The Cooley-Tukey butterflies of [`group_fft`], on inputs in bit-reversed
/// order.
fn group_butterflies<G: CurveExt>(a: &mut [G], twiddle_chunk: usize, twiddles: &[G::ScalarExt]) {
    if a.len() == 1 {
        return;
    }
    let (left, right) = a.split_at_mut(a.len() / 2);
    rayon::join(
        || group_butterflies(left, twiddle_chunk * 2, twiddles),
        || group_butterflies(right, twiddle_chunk * 2, twiddles),
    );
    (left.par_iter_mut().zip(right.par_iter_mut()).enumerate())
        .with_min_len(64)
        .for_each(|(i, (a, b))| {
            let mut t = *b;
            if i > 0 {
                t *= twiddles[i * twiddle_chunk];
            }
            *b = *a - t;
            *a += t;
        });
}

/// Sequential Horner evaluation. Use inside `par_iter` batches where
/// outer parallelism replaces the per-call parallelism of
/// [`eval_polynomial`].
pub fn eval_polynomial_seq<F: Field>(poly: &[F], point: F) -> F {
    poly.iter().rev().fold(F::ZERO, |acc, coeff| acc * point + coeff)
}

/// Evaluates a polynomial (in coefficient form) at `point`.
/// Internally parallel — for batched evaluations prefer
/// [`eval_polynomial_seq`] inside a `par_iter`.
pub fn eval_polynomial<F: Field>(poly: &[F], point: F) -> F {
    let n = poly.len();
    let num_threads = rayon::current_num_threads();
    if n * 2 < num_threads {
        eval_polynomial_seq(poly, point)
    } else {
        let chunk_size = n.div_ceil(num_threads);
        let mut parts = vec![F::ZERO; num_threads];
        rayon::scope(|scope| {
            for (chunk_idx, (out, poly)) in
                parts.chunks_mut(1).zip(poly.chunks(chunk_size)).enumerate()
            {
                scope.spawn(move |_| {
                    let start = chunk_idx * chunk_size;
                    out[0] = eval_polynomial_seq(poly, point)
                        * point.pow_vartime([start as u64, 0, 0, 0]);
                });
            }
        });
        parts.iter().fold(F::ZERO, |acc, coeff| acc + coeff)
    }
}

/// This computes the inner product of two vectors `a` and `b`.
///
/// This function will panic if the two vectors are not the same size.
pub fn compute_inner_product<F: Field>(a: &[F], b: &[F]) -> F {
    // TODO: parallelize?
    assert_eq!(a.len(), b.len());

    let mut acc = F::ZERO;
    for (a, b) in a.iter().zip(b.iter()) {
        acc += (*a) * (*b);
    }

    acc
}

/// Divides polynomial `a` in `X` by `X - b` with
/// no remainder.
pub fn kate_division<'a, F, I>(a: I, mut b: F) -> Vec<F>
where
    F: Field,
    I: IntoIterator<Item = &'a F>,
    I::IntoIter: DoubleEndedIterator + ExactSizeIterator,
{
    b = -b;
    let a = a.into_iter();

    let mut q = vec![F::ZERO; a.len() - 1];

    let mut tmp = F::ZERO;
    for (q, r) in q.iter_mut().rev().zip(a.rev()) {
        let mut lead_coeff = *r;
        lead_coeff.sub_assign(&tmp);
        *q = lead_coeff;
        tmp = lead_coeff;
        tmp.mul_assign(&b);
    }

    q
}

/// The evaluation at `x` of the polynomial of degree below `points.len()` that
/// takes the value `evals_i` at `points_i`,
/// `Σ_i evals_i · Π_{j ≠ i} (x - points_j) / (points_i - points_j)`,
/// as a pair `(s, v)` with `v = 1 / Π_j (x - points_j)` and the evaluation
/// equal to `s / v`.
///
/// # Panics
///
/// If `x` is one of `points`.
pub fn eval_interpolant<F: Field>(points: &[F], evals: &[F], x: F) -> (F, F) {
    assert_eq!(points.len(), evals.len());
    // In factored form, the evaluation is
    // `Π_j (x - points_j) · Σ_i evals_i / ((x - points_i) Π_{j≠i} (points_i -
    // points_j))`.
    let mut denoms: Vec<F> = (points.iter().enumerate())
        .map(|(i, point_i)| {
            (points.iter().enumerate())
                .filter(|(j, _)| *j != i)
                .fold(x - point_i, |acc, (_, point_j)| acc * (*point_i - point_j))
        })
        .chain([points.iter().map(|point| x - point).product()])
        .collect();
    denoms.iter_mut().batch_invert();
    let vanishing_inv = denoms.pop().unwrap();
    assert!(
        bool::from(!vanishing_inv.is_zero()),
        "x is an interpolation point"
    );
    let sum = evals.iter().zip(&denoms).map(|(eval, denom)| *eval * denom).sum();
    (sum, vanishing_inv)
}

/// A point `x` and all its `t`-th roots `p`, each with an evaluation:
/// `(x, [(p, eval)])`.
pub(crate) type Coset<F> = (F, Vec<(F, F)>);

/// The evaluation at `z` of the polynomial interpolating the given cosets of
/// points with their evaluations, as the pair `(s, v)` of [`eval_interpolant`]:
/// here `v = 1 / Z(z)`, for `Z(X) = Π_j (X^t - x_j)` the vanishing polynomial
/// of the cosets.
///
/// The Lagrange basis at `p` in coset `j` is
/// `Z(z) p / ((z - p) t x_j Π_{k≠j} (x_j - x_k))`.
///
/// # Panics
///
/// If `z` is one of the points, or if the `x_j` of the cosets are not distinct
/// and non-zero.
pub(crate) fn eval_interpolant_on_cosets<F: PrimeField>(
    t: usize,
    cosets: &[Coset<F>],
    z: F,
) -> (F, F) {
    let z_pow_t = z.pow_vartime([t as u64]);
    let vanishing: F = cosets.iter().map(|(x, _)| z_pow_t - x).product();

    // The evaluation is
    // `Z(z) · Σ_j Σ_p eval_p p / ((z - p) t x_j Π_{k≠j} (x_j - x_k))`.
    let mut denoms: Vec<F> = (cosets.iter().enumerate())
        .flat_map(|(j, (xj, coset))| {
            // t x_j Π_{k≠j} (x_j - x_k)
            let den = (cosets.iter().enumerate())
                .filter(|(k, _)| *k != j)
                .fold(F::from(t as u64) * xj, |acc, (_, (xk, _))| acc * (*xj - xk));
            coset.iter().map(move |(p, _)| (z - p) * den)
        })
        .chain([vanishing])
        .collect();
    assert!(
        denoms.iter().all(|denom| !denom.is_zero_vartime()),
        "z is an interpolation point, or the cosets are not distinct and non-zero"
    );
    denoms.iter_mut().batch_invert();
    let vanishing_inv = denoms.pop().unwrap();
    let sum = (cosets.iter().flat_map(|(_, coset)| coset))
        .zip(&denoms)
        .map(|((p, eval), denom)| *eval * p * denom)
        .sum();
    (sum, vanishing_inv)
}

/// The quotient of `poly`, in coefficient form, by `∏_i (X - roots_i)`,
/// discarding the remainder.
///
/// This equals dividing `poly` by each `X - roots_i` in turn with
/// [`kate_division`], but divides by the product at once, skipping its zero
/// coefficients. That is cheaper when the product is sparse, as for the
/// `t`-th roots of a point, whose product is `X^t - x`.
pub fn divide_by_roots<F: Field>(poly: &[F], roots: &[F]) -> Vec<F> {
    let mut vanishing = vec![F::ONE];
    for root in roots {
        let mut next = vec![F::ZERO; vanishing.len() + 1];
        for (i, coeff) in vanishing.iter().enumerate() {
            next[i + 1] += coeff;
            next[i] -= *coeff * root;
        }
        vanishing = next;
    }
    let degree = roots.len();
    let terms: Vec<(usize, F)> = (vanishing[..degree].iter().enumerate())
        .filter(|(_, coeff)| !bool::from(coeff.is_zero()))
        .map(|(j, coeff)| (j, *coeff))
        .collect();

    let mut remainder = poly.to_vec();
    let mut quotient = vec![F::ZERO; poly.len().saturating_sub(degree)];
    for i in (degree..poly.len()).rev() {
        let lead = remainder[i];
        quotient[i - degree] = lead;
        for (j, coeff) in &terms {
            remainder[i - degree + j] -= lead * coeff;
        }
    }
    quotient
}

/// This utility function will parallelize an operation that is to be
/// performed over a mutable slice.
pub fn parallelize<T: Send, F: Fn(&mut [T], usize) + Send + Sync + Clone>(v: &mut [T], f: F) {
    // Algorithm rationale:
    //
    // Using the stdlib `chunks_mut` will lead to severe load imbalance.
    // From https://github.com/rust-lang/rust/blob/e94bda3/library/core/src/slice/iter.rs#L1607-L1637
    // if the division is not exact, the last chunk will be the remainder.
    //
    // Dividing 40 items on 12 threads will lead to a chunk size of 40/12 = 3,
    // There will be a 13 chunks of size 3 and 1 of size 1 distributed on 12
    // threads. This leads to 1 thread working on 6 iterations, 1 on 4
    // iterations and 10 on 3 iterations, a load imbalance of 2x.
    //
    // Instead we can divide work into chunks of size
    // 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3 = 4*4 + 3*8 = 40
    //
    // This would lead to a 6/4 = 1.5x speedup compared to naive chunks_mut
    //
    // See also OpenMP spec (page 60)
    // http://www.openmp.org/mp-documents/openmp-4.5.pdf
    // "When no chunk_size is specified, the iteration space is divided into chunks
    // that are approximately equal in size, and at most one chunk is distributed to
    // each thread. The size of the chunks is unspecified in this case."
    // This implies chunks are the same size ±1

    let f = &f;
    let total_iters = v.len();
    let num_threads = rayon::current_num_threads();
    let base_chunk_size = total_iters / num_threads;
    let cutoff_chunk_id = total_iters % num_threads;
    let split_pos = cutoff_chunk_id * (base_chunk_size + 1);
    let (v_hi, v_lo) = v.split_at_mut(split_pos);

    rayon::scope(|scope| {
        // Skip special-case: number of iterations is cleanly divided by number of
        // threads.
        if cutoff_chunk_id != 0 {
            for (chunk_id, chunk) in v_hi.chunks_exact_mut(base_chunk_size + 1).enumerate() {
                let offset = chunk_id * (base_chunk_size + 1);
                scope.spawn(move |_| f(chunk, offset));
            }
        }
        // Skip special-case: less iterations than number of threads.
        if base_chunk_size != 0 {
            for (chunk_id, chunk) in v_lo.chunks_exact_mut(base_chunk_size).enumerate() {
                let offset = split_pos + (chunk_id * base_chunk_size);
                scope.spawn(move |_| f(chunk, offset));
            }
        }
    });
}

/// Returns coefficients of an n - 1 degree polynomial given a set of n points
/// and their evaluations. This function will panic if two values in `points`
/// are the same.
pub fn lagrange_interpolate<F: Field + Ord>(points: &[F], evals: &[F]) -> Vec<F> {
    assert_eq!(points.len(), evals.len());
    {
        let mut sorted_points = points.to_vec();
        sorted_points.sort();
        assert!(!sorted_points.windows(2).any(|w| w[0] == w[1]));
    }

    if points.len() == 1 {
        // Constant polynomial
        vec![evals[0]]
    } else {
        let mut denoms = Vec::with_capacity(points.len());
        for (j, x_j) in points.iter().enumerate() {
            let mut denom = Vec::with_capacity(points.len() - 1);
            for x_k in points.iter().enumerate().filter(|&(k, _)| k != j).map(|a| a.1) {
                denom.push(*x_j - x_k);
            }
            denoms.push(denom);
        }
        // Compute (x_j - x_k)^(-1) for each j != i
        denoms.iter_mut().flat_map(|v| v.iter_mut()).batch_invert();

        let mut final_poly = vec![F::ZERO; points.len()];
        for (j, (denoms, eval)) in denoms.into_iter().zip(evals.iter()).enumerate() {
            let mut tmp: Vec<F> = Vec::with_capacity(points.len());
            let mut product = Vec::with_capacity(points.len() - 1);
            tmp.push(F::ONE);
            for (x_k, denom) in
                points.iter().enumerate().filter(|&(k, _)| k != j).map(|a| a.1).zip(denoms)
            {
                product.resize(tmp.len() + 1, F::ZERO);
                for ((a, b), product) in tmp
                    .iter()
                    .chain(std::iter::once(&F::ZERO))
                    .zip(std::iter::once(&F::ZERO).chain(tmp.iter()))
                    .zip(product.iter_mut())
                {
                    *product = *a * (-denom * x_k) + *b * denom;
                }
                std::mem::swap(&mut tmp, &mut product);
            }
            assert_eq!(tmp.len(), points.len());
            assert_eq!(product.len(), points.len() - 1);
            for (final_coeff, interpolation_coeff) in final_poly.iter_mut().zip(tmp) {
                *final_coeff += interpolation_coeff * eval;
            }
        }
        final_poly
    }
}

use num_bigint::BigUint;

/// Truncates a scalar field element to half its byte size.
///
/// This function reduces a scalar field element `scalar` to half its size by
/// retaining only the lower half of its little-endian byte representation.
///
/// # Note
/// For cryptographically secure elliptic curves, the scalar field is
/// approximately twice the size of the security parameter. When scalars are
/// sampled uniformly at random, truncating to half the field size retains
/// sufficient entropy for security while reducing computational overhead.
///
/// # Warning
/// 128 bits may not be enough entropy depending on the application. For
/// example, it makes a collision attack feasible with 2^64 memory and ~2^64
/// operations.
pub(crate) fn truncate<F: PrimeField>(scalar: F) -> F {
    let nb_bytes = F::NUM_BITS.div_ceil(8).div_ceil(2) as usize;
    let bytes = scalar.to_repr().as_ref()[..nb_bytes].to_vec();
    let bi = BigUint::from_bytes_le(&bytes);
    F::from_str_vartime(&BigUint::to_string(&bi)).unwrap()
}

pub(crate) fn truncated_powers<F: PrimeField>(base: F) -> impl Iterator<Item = F> {
    powers(base).map(truncate)
}

pub(crate) fn powers<F: Field>(base: F) -> impl Iterator<Item = F> {
    std::iter::successors(Some(F::ONE), move |power| Some(base * power))
}

pub(crate) fn inner_product<F: PrimeField, T: Mul<F, Output = T> + Add<T, Output = T> + Clone>(
    polys: &[T],
    scalars: impl Iterator<Item = F>,
) -> T {
    polys
        .iter()
        .zip(scalars)
        .map(|(p, s)| p.clone() * s)
        .reduce(|acc, p| acc + p)
        .unwrap()
}

/// Computes the inner product of a set of polynomial evaluations and a set of
/// scalar values. This function computes the weighted sum of polynomial
/// evaluations. Each vector in `evals_set` is multiplied element-wise by a
/// corresponding scalar from `scalars`, and the results are accumulated
/// into a single vector.
pub(crate) fn evals_inner_product<F: PrimeField + Clone>(
    evals_set: &[Vec<F>],
    scalars: &[F],
) -> Vec<F> {
    let mut res = vec![F::ZERO; evals_set[0].len()];
    for (poly_evals, s) in evals_set.iter().zip(scalars) {
        for i in 0..res.len() {
            res[i] += poly_evals[i] * s;
        }
    }
    res
}

/// Multi scalar multiplication engine
pub trait MSM<C: PrimeCurveAffine>: Clone + Debug + Send + Sized + Sync {
    /// Add arbitrary term (the scalar and the point).
    fn append_term(&mut self, scalar: C::Scalar, point: C::Curve, label: PolynomialLabel);

    /// Add another multiexp into this one.
    fn add_msm(&mut self, other: &Self);

    /// Scale all scalars in the MSM by some scaling factor.
    fn scale(&mut self, factor: C::Scalar);

    /// Perform multiexp and check that it results in zero.
    fn check(&self) -> bool;

    /// Perform multiexp and return the result.
    fn eval(&self) -> C::Curve;

    /// Return base points.
    fn bases(&self) -> Vec<C::Curve>;

    /// Scalars.
    fn scalars(&self) -> Vec<C::Scalar>;

    /// Base labels.
    fn labels(&self) -> Vec<PolynomialLabel>;
}

#[cfg(test)]
use midnight_curves::Fq as Scalar;
#[cfg(test)]
use rand_core::OsRng;

use crate::poly::PolynomialLabel;

#[test]
fn test_lagrange_interpolate() {
    let rng = OsRng;

    let points = (0..5).map(|_| Scalar::random(rng)).collect::<Vec<_>>();
    let evals = (0..5).map(|_| Scalar::random(rng)).collect::<Vec<_>>();

    for coeffs in 0..5 {
        let points = &points[0..coeffs];
        let evals = &evals[0..coeffs];

        let poly = lagrange_interpolate(points, evals);
        assert_eq!(poly.len(), points.len());

        for (point, eval) in points.iter().zip(evals) {
            assert_eq!(eval_polynomial(&poly, *point), *eval);
        }
    }
}

#[test]
fn test_divide_by_roots() {
    let poly: Vec<Scalar> = (0..64).map(|_| Scalar::random(OsRng)).collect();
    let x = Scalar::random(OsRng).square().square();
    // Arbitrary roots, and the 4th roots of a point.
    let fourth_roots = {
        let r = x.sqrt().unwrap().sqrt().unwrap();
        let i = Scalar::ROOT_OF_UNITY.pow_vartime([1u64 << (Scalar::S - 2)]);
        vec![r, r * i, r * i * i, r * i * i * i]
    };
    for roots in [
        (0..5).map(|_| Scalar::random(OsRng)).collect(),
        fourth_roots,
    ] {
        let expected = roots.iter().fold(poly.clone(), |acc, root| kate_division(&acc, *root));
        assert_eq!(divide_by_roots(&poly, &roots), expected);
    }
}

#[test]
fn test_eval_interpolant() {
    let points: Vec<Scalar> = (0..6).map(|_| Scalar::random(OsRng)).collect();
    let evals: Vec<Scalar> = (0..6).map(|_| Scalar::random(OsRng)).collect();
    for len in 1..=6 {
        let (points, evals) = (&points[..len], &evals[..len]);
        let poly = lagrange_interpolate(points, evals);
        let x = Scalar::random(OsRng);
        let (sum, vanishing_inv) = eval_interpolant(points, evals, x);
        assert_eq!(sum, eval_polynomial(&poly, x) * vanishing_inv);
        let vanishing: Scalar = points.iter().map(|point| x - point).product();
        assert_eq!(vanishing_inv * vanishing, Scalar::ONE);
    }
}

#[test]
fn test_eval_interpolant_on_cosets() {
    for t in [2usize, 4, 8] {
        let omega = Scalar::ROOT_OF_UNITY.pow_vartime([1u64 << (Scalar::S - t.trailing_zeros())]);
        for nb_cosets in 1..=3 {
            let cosets: Vec<Coset<Scalar>> = (0..nb_cosets)
                .map(|_| {
                    let r = Scalar::random(OsRng);
                    let roots = std::iter::successors(Some(r), |p| Some(*p * omega)).take(t);
                    let coset = roots.map(|p| (p, Scalar::random(OsRng))).collect();
                    (r.pow_vartime([t as u64]), coset)
                })
                .collect();
            let (points, evals): (Vec<_>, Vec<_>) =
                cosets.iter().flat_map(|(_, coset)| coset.iter().copied()).unzip();
            let z = Scalar::random(OsRng);
            assert_eq!(
                eval_interpolant_on_cosets(t, &cosets, z),
                eval_interpolant(&points, &evals, z)
            );
        }
    }
}
