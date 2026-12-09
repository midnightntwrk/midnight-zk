//! The Poseidon permutation of 8 states at once, with AVX-512: every vector
//! holds an element of the 8 states, one per 64-bit lane. Elements are kept in
//! `[0, 2^64)`, not necessarily reduced.

use core::{
    arch::x86_64::*,
    ops::{Add, Mul, Neg, Sub},
};

use super::{
    F, HALF_FULL_ROUNDS, Lane, MDS_CIRC, MDS_DIAG_0, PARTIAL_ROUNDS, WIDTH,
    constants::{
        FAST_PARTIAL_FIRST_ROUND_CONSTANT, FAST_PARTIAL_ROUND_CONSTANTS,
        FAST_PARTIAL_ROUND_INITIAL_MATRIX, FAST_PARTIAL_ROUND_VS, FAST_PARTIAL_ROUND_W_HATS,
        ROUND_CONSTANTS,
    },
    mds_multiply_freq,
};
use crate::goldilocks::EPSILON;

type V = __m512i;

#[inline]
#[target_feature(enable = "avx512f")]
fn splat(x: u64) -> V {
    _mm512_set1_epi64(x as i64)
}

/// `a + b`.
#[inline]
#[target_feature(enable = "avx512f")]
fn add(a: V, b: V) -> V {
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

/// `a b`.
#[inline]
#[target_feature(enable = "avx512f")]
fn mul(a: V, b: V) -> V {
    let (lo, hi) = mul128(a, b);
    reduce128(lo, hi)
}

/// `a b + c`.
#[inline]
#[target_feature(enable = "avx512f")]
fn mul_add(a: V, b: V, c: V) -> V {
    let (lo, hi) = mul128(a, b);
    let lo = _mm512_add_epi64(lo, c);
    // The high half of a product is at most `2^64 - 2`.
    let carry = _mm512_cmplt_epu64_mask(lo, c);
    reduce128(lo, _mm512_mask_add_epi64(hi, carry, hi, splat(1)))
}

/// `Σ_j a_j b_j`, accumulated over 192 bits and reduced once.
#[inline]
#[target_feature(enable = "avx512f")]
fn dot(terms: impl Iterator<Item = (V, V)>) -> V {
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

#[inline]
#[target_feature(enable = "avx512f")]
fn sbox(x: V) -> V {
    let square = |x: V| {
        let (lo, hi) = square128(x);
        reduce128(lo, hi)
    };
    let x2 = square(x);
    mul(mul(x2, x), square(x2))
}

/// A vector as a [`Lane`] of the 4-point FFTs of the MDS matrix.
#[derive(Clone, Copy)]
struct W(V);

impl Add for W {
    type Output = W;
    #[inline(always)]
    fn add(self, other: W) -> W {
        // SAFETY: only inlined in functions enabling AVX-512.
        W(unsafe { _mm512_add_epi64(self.0, other.0) })
    }
}

impl Sub for W {
    type Output = W;
    #[inline(always)]
    fn sub(self, other: W) -> W {
        // SAFETY: only inlined in functions enabling AVX-512.
        W(unsafe { _mm512_sub_epi64(self.0, other.0) })
    }
}

impl Neg for W {
    type Output = W;
    #[inline(always)]
    fn neg(self) -> W {
        // SAFETY: only inlined in functions enabling AVX-512.
        W(unsafe { _mm512_setzero_si512() }) - self
    }
}

/// The product by a small constant, as shifts and additions.
impl Mul<i64> for W {
    type Output = W;
    #[inline(always)]
    fn mul(self, c: i64) -> W {
        let m = c.unsigned_abs();
        // SAFETY: only inlined in functions enabling AVX-512.
        let shifted =
            |bit: u64| W(unsafe { _mm512_sllv_epi64(self.0, _mm512_set1_epi64(bit as i64)) });
        let terms = (0..64).filter(|bit| (m >> bit) & 1 == 1).map(shifted);
        let product = terms.fold(W(unsafe { _mm512_setzero_si512() }), |acc, t| acc + t);
        if c < 0 { -product } else { product }
    }
}

impl Lane for W {}

/// The product of the MDS matrix and `state`, on the low and high halves of
/// the elements in the frequency domain, whose results fit in 64 bits.
#[inline]
#[target_feature(enable = "avx512f")]
fn mds_layer(state: &mut [V; WIDTH]) {
    let eps = splat(EPSILON);
    let mut low = [W(_mm512_setzero_si512()); WIDTH];
    let mut high = low;
    for i in 0..WIDTH {
        low[i] = W(_mm512_and_si512(state[i], eps));
        high[i] = W(_mm512_srli_epi64::<32>(state[i]));
    }
    let (diag_lo, diag_hi) = (low[0] * MDS_DIAG_0 as i64, high[0] * MDS_DIAG_0 as i64);
    let (mut low, mut high) = (mds_multiply_freq(low), mds_multiply_freq(high));
    (low[0], high[0]) = (low[0] + diag_lo, high[0] + diag_hi);
    for r in 0..WIDTH {
        let (sum_lo, sum_hi) = (low[r].0, high[r].0);
        // `sum_lo + 2^32 sum_hi`, below `2^96`, then reduced.
        let lo = _mm512_add_epi64(sum_lo, _mm512_slli_epi64::<32>(sum_hi));
        let carry = _mm512_cmplt_epu64_mask(lo, sum_lo);
        let hi = _mm512_srli_epi64::<32>(sum_hi);
        let hi = _mm512_mask_add_epi64(hi, carry, hi, splat(1));
        let t = _mm512_sub_epi64(_mm512_slli_epi64::<32>(hi), hi);
        let sum = _mm512_add_epi64(lo, t);
        let carry = _mm512_cmplt_epu64_mask(sum, t);
        state[r] = _mm512_mask_add_epi64(sum, carry, sum, eps);
    }
}

#[inline]
#[target_feature(enable = "avx512f")]
fn full_rounds(state: &mut [V; WIDTH], rounds: core::ops::Range<usize>) {
    for round in rounds {
        for (x, c) in state.iter_mut().zip(&ROUND_CONSTANTS[round]) {
            *x = sbox(add(*x, splat(*c)));
        }
        mds_layer(state);
    }
}

#[inline]
#[target_feature(enable = "avx512f")]
fn partial_rounds(state: &mut [V; WIDTH]) {
    for (x, c) in state.iter_mut().zip(&FAST_PARTIAL_FIRST_ROUND_CONSTANT) {
        *x = add(*x, splat(*c));
    }
    let mut init = [state[0]; WIDTH];
    for (c, x) in init[1..].iter_mut().enumerate() {
        let column = FAST_PARTIAL_ROUND_INITIAL_MATRIX.iter().map(|row| row[c]);
        *x = dot(state[1..].iter().zip(column).map(|(s, t)| (*s, splat(t))));
    }
    *state = init;
    for (i, c) in FAST_PARTIAL_ROUND_CONSTANTS.iter().enumerate() {
        let s0 = add(sbox(state[0]), splat(*c));
        let ws = FAST_PARTIAL_ROUND_W_HATS[i].iter().map(|w| splat(*w));
        let terms = state[1..].iter().copied().zip(ws);
        let first = dot(core::iter::once((s0, splat(MDS_CIRC[0] + MDS_DIAG_0))).chain(terms));
        for (j, v) in FAST_PARTIAL_ROUND_VS[i].iter().enumerate() {
            state[j + 1] = mul_add(s0, splat(*v), state[j + 1]);
        }
        state[0] = first;
    }
}

/// The permutation of each of the 8 states of `states`.
#[target_feature(enable = "avx512f")]
pub(super) fn permutation_x8(states: &mut [[F; WIDTH]]) {
    let mut state: [V; WIDTH] = core::array::from_fn(|i| {
        _mm512_set_epi64(
            states[7][i].0 as i64,
            states[6][i].0 as i64,
            states[5][i].0 as i64,
            states[4][i].0 as i64,
            states[3][i].0 as i64,
            states[2][i].0 as i64,
            states[1][i].0 as i64,
            states[0][i].0 as i64,
        )
    });
    full_rounds(&mut state, 0..HALF_FULL_ROUNDS);
    partial_rounds(&mut state);
    full_rounds(
        &mut state,
        HALF_FULL_ROUNDS + PARTIAL_ROUNDS..2 * HALF_FULL_ROUNDS + PARTIAL_ROUNDS,
    );
    for (i, x) in state.iter().enumerate() {
        let mut lanes = [0u64; 8];
        // SAFETY: `lanes` holds 64 bytes.
        unsafe { _mm512_storeu_si512(lanes.as_mut_ptr().cast(), *x) };
        lanes.iter().zip(states.iter_mut()).for_each(|(v, s)| s[i] = F(*v));
    }
}
