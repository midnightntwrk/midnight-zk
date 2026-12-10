use std::any::TypeId;

use ff::Field;
use group::{GroupOpsOwned, ScalarMulOwned};

use crate::bls12_381::Fq;
#[cfg(all(target_arch = "x86_64", any(test, feature = "dev-curves")))]
use crate::goldilocks::Goldilocks;
pub use crate::{CurveAffine, CurveExt};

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

/// Reverse the low `log_n` bits of `n`. Requires `log_n > 0`.
fn bitreverse(n: usize, log_n: u32) -> usize {
    n.reverse_bits() >> (usize::BITS - log_n)
}

/// Precompute twiddle factors `[1, ω, ω², …, ω^(n/2 - 1)]` for an FFT of size
/// `2^log_n`.
pub fn compute_twiddles<Scalar: Field>(omega: &Scalar, log_n: u32) -> Vec<Scalar> {
    let half_n = 1usize << (log_n - 1);
    let mut twiddles = Vec::with_capacity(half_n);
    let mut w = Scalar::ONE;
    for _ in 0..half_n {
        twiddles.push(w);
        w *= omega;
    }
    twiddles
}

/// Performs a radix-2 Fast-Fourier Transformation (FFT) on a vector of size
/// `n = 2^log_n`. Interprets `a` as the coefficients of a polynomial of degree
/// `n - 1` and transforms it into evaluations at each of the `n` distinct
/// powers of `omega`. This transformation is invertible by providing `ω⁻¹` in
/// place of `ω` and dividing each resulting element by `n`.
///
/// Uses multithreading if beneficial.
pub fn best_fft<Scalar: Field, G: FftGroup<Scalar>>(a: &mut [G], omega: Scalar, log_n: u32) {
    let twiddles = compute_twiddles(&omega, log_n);
    best_fft_with_twiddles(a, &twiddles, log_n);
}

/// Same as [`best_fft`] but uses precomputed twiddle factors.
/// Use [`compute_twiddles`] to generate the twiddle array.
pub fn best_fft_with_twiddles<Scalar: Field, G: FftGroup<Scalar>>(
    a: &mut [G],
    twiddles: &[Scalar],
    log_n: u32,
) {
    let n = a.len();
    assert_eq!(n, 1 << log_n);

    for k in 0..n {
        let rk = bitreverse(k, log_n);
        if k < rk {
            a.swap(rk, k);
        }
    }

    let log_threads = rayon::current_num_threads().ilog2();
    if log_n <= log_threads {
        let mut chunk = 2_usize;
        let mut twiddle_chunk = n / 2;
        for _ in 0..log_n {
            a.chunks_mut(chunk).for_each(|coeffs| {
                let (left, right) = coeffs.split_at_mut(chunk / 2);

                // Case when twiddle factor is one.
                let (a, left) = left.split_at_mut(1);
                let (b, right) = right.split_at_mut(1);
                let t = b[0];
                b[0] = a[0];
                a[0] += &t;
                b[0] -= &t;

                left.iter_mut().zip(right.iter_mut()).enumerate().for_each(|(i, (a, b))| {
                    let mut t = *b;
                    t *= &twiddles[(i + 1) * twiddle_chunk];
                    *b = *a;
                    *a += &t;
                    *b -= &t;
                });
            });
            chunk *= 2;
            twiddle_chunk /= 2;
        }
    } else {
        recursive_butterfly_arithmetic(a, n, 1, twiddles)
    }
}

/// Below this size, the halves of an FFT are not transformed in parallel.
const PARALLEL_SIZE: usize = 1 << 12;

/// Runs `a` and `b`, in parallel if the FFT they split is of size `n` at least
/// [`PARALLEL_SIZE`].
fn join(n: usize, a: impl FnOnce() + Send, b: impl FnOnce() + Send) {
    match n < PARALLEL_SIZE {
        true => (a(), b()),
        false => rayon::join(a, b),
    };
}

/// FFT for the `coeff_to_extended` pattern: the first `n_real` entries of `a`
/// hold coefficients and the rest are zero-padded out to `2^log_n`. Exploits
/// the zero-padded structure to skip butterfly work on all-zero subtrees.
pub fn fft_coeff_to_extended<Scalar: Field, G: FftGroup<Scalar>>(
    a: &mut [G],
    twiddles: &[Scalar],
    log_n: u32,
    n_real: usize,
) {
    fft_dif_pruned(a, twiddles, n_real);
    for k in 0..a.len() {
        let rk = bitreverse(k, log_n);
        if k < rk {
            a.swap(rk, k);
        }
    }
}

/// [`fft_coeff_to_extended`], with the result in bit-reversed order.
///
/// Uses pruned DIF (Gentleman-Sande): large-stride butterflies come first, the
/// butterflies whose operands are both zero are skipped and `(data, 0)`
/// butterflies are replaced with a single multiply.
pub fn fft_dif_pruned<Scalar: Field, G: FftGroup<Scalar>>(
    a: &mut [G],
    twiddles: &[Scalar],
    n_real: usize,
) {
    assert!(a.len().is_power_of_two());
    recursive_dif_pruned(a, a.len(), 1, twiddles, n_real);
}

/// Recursive DIF butterflies assuming the first `nz` entries of `a` are
/// potentially non-zero and the remaining `n - nz` are zero. Maintains this
/// "data-at-front" invariant across recursive calls.
fn recursive_dif_pruned<Scalar: Field, G: FftGroup<Scalar>>(
    a: &mut [G],
    n: usize,
    tc: usize,
    tw: &[Scalar],
    nz: usize,
) {
    if nz == 0 {
        return;
    }
    if n == 2 {
        // Base case. GS butterfly on (a[0], a[1]). Correct whether a[1] is
        // zero (nz == 1) or not, since (a, 0; tw) → (a, a·tw).
        gs(a, 0, 1, &tw[0]);
        return;
    }

    let h = n / 2;

    #[cfg(all(target_arch = "x86_64", any(test, feature = "dev-curves")))]
    if h.is_multiple_of(8)
        && nz.is_multiple_of(8)
        && TypeId::of::<G>() == TypeId::of::<Goldilocks>()
        && TypeId::of::<Scalar>() == TypeId::of::<Goldilocks>()
        && std::is_x86_feature_detected!("avx512f")
    {
        // SAFETY: G == Scalar == Goldilocks verified by TypeId, and AVX-512 is
        // available.
        unsafe {
            let a = &mut *(a as *mut [G] as *mut [Goldilocks]);
            let tw = &*(tw as *const [Scalar] as *const [Goldilocks]);
            dif_level_x8(a, h, tc, tw, nz);
        }
    } else if nz <= h {
        // Right half is entirely zero. The GS butterfly (a, 0; tw) simplifies
        // to (a, a·tw): the low half keeps a[i], the high half becomes a[i]·tw.
        // The tail of the left half stays zero.
        for i in 0..nz {
            a[i + h] = a[i];
            a[i + h] *= &tw[i * tc];
        }
    } else {
        // Both halves carry data. Full butterflies across the split. Pairs
        // with i >= nz - h have a[i+h] == 0, which the butterfly still
        // handles correctly (one extra mul each; not worth a special case).
        for i in 0..h {
            gs(a, i, i + h, &tw[i * tc]);
        }
    }

    // After the split, each half holds exactly `min(nz, h)` potentially
    // non-zero entries, placed at the front.
    let child_nz = nz.min(h);
    let (left, right) = a.split_at_mut(h);
    join(
        n,
        || recursive_dif_pruned(left, h, tc * 2, tw, child_nz),
        || recursive_dif_pruned(right, h, tc * 2, tw, child_nz),
    );
}

/// The butterflies of a level of [`recursive_dif_pruned`] on Goldilocks, 8 at
/// once with AVX-512, for `h` and `nz` multiples of 8.
#[cfg(all(target_arch = "x86_64", any(test, feature = "dev-curves")))]
#[target_feature(enable = "avx512f")]
unsafe fn dif_level_x8(a: &mut [Goldilocks], h: usize, tc: usize, tw: &[Goldilocks], nz: usize) {
    use core::arch::x86_64::*;

    use crate::goldilocks::avx512::{add, mul, sub};
    let p = a.as_mut_ptr() as *mut i64;
    let t = tw.as_ptr() as *const i64;
    let steps = _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0);
    let steps = _mm512_mul_epu32(steps, _mm512_set1_epi64(tc as i64));
    // SAFETY: the indices are below `nz <= n` or `2h = n` for `a`, and the
    // twiddle indices below `h tc <= tw.len()`.
    unsafe {
        let mut idx = steps;
        let step = _mm512_set1_epi64((8 * tc) as i64);
        if nz <= h {
            for i in (0..nz).step_by(8) {
                let w = _mm512_i64gather_epi64::<8>(idx, t);
                let x = _mm512_loadu_si512(p.add(i).cast());
                _mm512_storeu_si512(p.add(i + h).cast(), mul(x, w));
                idx = _mm512_add_epi64(idx, step);
            }
        } else {
            for i in (0..h).step_by(8) {
                let w = _mm512_i64gather_epi64::<8>(idx, t);
                let x = _mm512_loadu_si512(p.add(i).cast());
                let y = _mm512_loadu_si512(p.add(i + h).cast());
                _mm512_storeu_si512(p.add(i).cast(), add(x, y));
                _mm512_storeu_si512(p.add(i + h).cast(), mul(sub(x, y), w));
                idx = _mm512_add_epi64(idx, step);
            }
        }
    }
}

/// In-place Gentleman-Sande butterfly on `a\[i\]` and `a\[j\]` with twiddle
/// `t`: (a\[i\], a\[j\]) ← (a\[i\] + a\[j\], (a\[i\] - a\[j\])·t).
#[inline(always)]
fn gs<Scalar: Field, G: FftGroup<Scalar>>(a: &mut [G], i: usize, j: usize, t: &Scalar) {
    if TypeId::of::<G>() == TypeId::of::<Fq>() && TypeId::of::<Scalar>() == TypeId::of::<Fq>() {
        // SAFETY: G == Fq == Scalar verified by TypeId, and i != j are both in
        // bounds: callers always supply i = k, j = k + h with k < h <= a.len()/2.
        unsafe {
            let p = a.as_mut_ptr() as *mut Fq;
            Fq::gs_butterfly(
                &mut *p.add(i),
                &mut *p.add(j),
                &*(t as *const Scalar as *const Fq),
            );
        }
    } else {
        let b = a[j];
        a[j] = a[i];
        a[i] += &b;
        a[j] -= &b;
        a[j] *= t;
    }
}

/// Recursive Cooley-Tukey (DIT) butterflies. Used by [`best_fft_with_twiddles`]
/// when the FFT size exceeds the available parallelism.
pub fn recursive_butterfly_arithmetic<Scalar: Field, G: FftGroup<Scalar>>(
    a: &mut [G],
    n: usize,
    twiddle_chunk: usize,
    twiddles: &[Scalar],
) {
    if n == 2 {
        let t = a[1];
        a[1] = a[0];
        a[0] += &t;
        a[1] -= &t;
    } else {
        let (left, right) = a.split_at_mut(n / 2);
        join(
            n,
            || recursive_butterfly_arithmetic(left, n / 2, twiddle_chunk * 2, twiddles),
            || recursive_butterfly_arithmetic(right, n / 2, twiddle_chunk * 2, twiddles),
        );

        // Case when twiddle factor is one.
        let (a, left) = left.split_at_mut(1);
        let (b, right) = right.split_at_mut(1);
        let t = b[0];
        b[0] = a[0];
        a[0] += &t;
        b[0] -= &t;

        left.iter_mut().zip(right.iter_mut()).enumerate().for_each(|(i, (a, b))| {
            let mut t = *b;
            t *= &twiddles[(i + 1) * twiddle_chunk];
            *b = *a;
            *a += &t;
            *b -= &t;
        });
    }
}

#[cfg(test)]
mod tests {
    use ff::{Field, PrimeField};
    use rand_core::OsRng;

    use super::*;
    use crate::goldilocks::Goldilocks;

    /// The pruned DIF FFT agrees with the radix-2 FFT, for every number of
    /// non-zero coefficients.
    #[test]
    fn test_fft_coeff_to_extended() {
        let log_n = 8;
        let omega = Goldilocks::ROOT_OF_UNITY.pow_vartime([1u64 << (Goldilocks::S - log_n)]);
        let twiddles = compute_twiddles(&omega, log_n);
        for n_real in [1, 4, 8, 32, 256] {
            let mut a = vec![Goldilocks::ZERO; 1 << log_n];
            a[..n_real].iter_mut().for_each(|x| *x = Goldilocks::random(OsRng));
            let mut expected = a.clone();
            best_fft_with_twiddles(&mut expected, &twiddles, log_n);
            fft_coeff_to_extended(&mut a, &twiddles, log_n, n_real);
            assert_eq!(a, expected);
        }
    }
}
