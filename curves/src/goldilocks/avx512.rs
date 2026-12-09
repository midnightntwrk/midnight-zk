//! Arithmetic in the Goldilocks field with AVX-512, on 8 elements at once,
//! one per 64-bit lane. Elements are kept in `[0, 2^64)`, not necessarily
//! reduced.
//!
//! The functions may only be called where AVX-512F is available.
#![allow(clippy::missing_safety_doc)]

use core::arch::x86_64::*;

use super::EPSILON;

/// 8 elements, one per 64-bit lane.
pub type V = __m512i;

/// `x` in every lane.
#[inline]
#[target_feature(enable = "avx512f")]
pub fn splat(x: u64) -> V {
    _mm512_set1_epi64(x as i64)
}

/// `a + b`.
#[inline]
#[target_feature(enable = "avx512f")]
pub fn add(a: V, b: V) -> V {
    let eps = splat(EPSILON);
    let s = _mm512_add_epi64(a, b);
    let carry = _mm512_cmplt_epu64_mask(s, a);
    let s = _mm512_mask_add_epi64(s, carry, s, eps);
    // Adding `EPSILON` after a carry overflows at most once more.
    let carry = _mm512_mask_cmplt_epu64_mask(carry, s, eps);
    _mm512_mask_add_epi64(s, carry, s, eps)
}

/// `lo + 2^64 hi` modulo `p`.
#[inline]
#[target_feature(enable = "avx512f")]
fn reduce128(lo: V, hi: V) -> V {
    let eps = splat(EPSILON);
    let (hi_hi, hi_lo) = (_mm512_srli_epi64::<32>(hi), _mm512_and_si512(hi, eps));
    // `lo + 2^64 hi_lo + 2^96 hi_hi = lo + EPSILON hi_lo - hi_hi`.
    let borrow = _mm512_cmplt_epu64_mask(lo, hi_hi);
    let t0 = _mm512_sub_epi64(lo, hi_hi);
    let t0 = _mm512_mask_sub_epi64(t0, borrow, t0, eps);
    let t1 = _mm512_sub_epi64(_mm512_slli_epi64::<32>(hi_lo), hi_lo);
    let r = _mm512_add_epi64(t0, t1);
    // `t1 < 2^64 - 2^33`, so adding `EPSILON` after a carry does not overflow.
    let carry = _mm512_cmplt_epu64_mask(r, t1);
    _mm512_mask_add_epi64(r, carry, r, eps)
}

/// `a b`, over 128 bits.
#[inline]
#[target_feature(enable = "avx512f")]
fn mul128(a: V, b: V) -> (V, V) {
    let (a_hi, b_hi) = (_mm512_srli_epi64::<32>(a), _mm512_srli_epi64::<32>(b));
    let lh = _mm512_mul_epu32(a, b_hi);
    combine(
        _mm512_mul_epu32(a, b),
        lh,
        _mm512_mul_epu32(a_hi, b),
        _mm512_mul_epu32(a_hi, b_hi),
    )
}

/// `a^2`, over 128 bits.
#[inline]
#[target_feature(enable = "avx512f")]
fn square128(a: V) -> (V, V) {
    let a_hi = _mm512_srli_epi64::<32>(a);
    let lh = _mm512_mul_epu32(a, a_hi);
    combine(_mm512_mul_epu32(a, a), lh, lh, _mm512_mul_epu32(a_hi, a_hi))
}

/// `ll + 2^32 (lh + hl) + 2^64 hh`, over 128 bits, from the products of the
/// 32-bit halves of two factors.
#[inline]
#[target_feature(enable = "avx512f")]
fn combine(ll: V, lh: V, hl: V, hh: V) -> (V, V) {
    let low = splat(EPSILON);
    let t = _mm512_add_epi64(hl, _mm512_srli_epi64::<32>(ll));
    let t2 = _mm512_add_epi64(lh, _mm512_and_si512(t, low));
    let lo = _mm512_or_si512(_mm512_slli_epi64::<32>(t2), _mm512_and_si512(ll, low));
    let hi = _mm512_add_epi64(
        hh,
        _mm512_add_epi64(_mm512_srli_epi64::<32>(t), _mm512_srli_epi64::<32>(t2)),
    );
    (lo, hi)
}

/// `a - b`.
#[inline]
#[target_feature(enable = "avx512f")]
pub fn sub(a: V, b: V) -> V {
    let eps = splat(EPSILON);
    let d = _mm512_sub_epi64(a, b);
    let borrow = _mm512_cmplt_epu64_mask(a, b);
    let e = _mm512_mask_sub_epi64(d, borrow, d, eps);
    // Subtracting `EPSILON` after a borrow underflows at most once more.
    let borrow = _mm512_mask_cmplt_epu64_mask(borrow, d, eps);
    _mm512_mask_sub_epi64(e, borrow, e, eps)
}

/// `a^2`.
#[inline]
#[target_feature(enable = "avx512f")]
pub fn square(a: V) -> V {
    let (lo, hi) = square128(a);
    reduce128(lo, hi)
}

/// `a b`.
#[inline]
#[target_feature(enable = "avx512f")]
pub fn mul(a: V, b: V) -> V {
    let (lo, hi) = mul128(a, b);
    reduce128(lo, hi)
}

/// `a b + c`.
#[inline]
#[target_feature(enable = "avx512f")]
pub fn mul_add(a: V, b: V, c: V) -> V {
    let (lo, hi) = mul128(a, b);
    let lo = _mm512_add_epi64(lo, c);
    // The high half of a product is at most `2^64 - 2`.
    let carry = _mm512_cmplt_epu64_mask(lo, c);
    reduce128(lo, _mm512_mask_add_epi64(hi, carry, hi, splat(1)))
}

/// `Σ_j a_j b_j`, accumulated over 192 bits and reduced once.
#[inline]
#[target_feature(enable = "avx512f")]
pub fn dot(terms: impl Iterator<Item = (V, V)>) -> V {
    let one = splat(1);
    let (mut lo, mut hi, mut top) = (
        _mm512_setzero_si512(),
        _mm512_setzero_si512(),
        _mm512_setzero_si512(),
    );
    for (a, b) in terms {
        let (l, h) = mul128(a, b);
        lo = _mm512_add_epi64(lo, l);
        let carry = _mm512_cmplt_epu64_mask(lo, l);
        let h = _mm512_mask_add_epi64(h, carry, h, one);
        hi = _mm512_add_epi64(hi, h);
        // `h` is at most `2^64 - 2`, so the carries are at most one each.
        let carry = _mm512_cmplt_epu64_mask(hi, h);
        top = _mm512_mask_add_epi64(top, carry, top, one);
    }
    // `2^128 = -2^32` modulo `p`, and `top 2^32 < p`.
    let r = reduce128(lo, hi);
    let t = _mm512_slli_epi64::<32>(top);
    let borrow = _mm512_cmplt_epu64_mask(r, t);
    let r = _mm512_sub_epi64(r, t);
    _mm512_mask_sub_epi64(r, borrow, r, splat(EPSILON))
}
