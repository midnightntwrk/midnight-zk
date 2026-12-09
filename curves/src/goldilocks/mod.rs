//! The Goldilocks field, of prime order `p = 2^64 - 2^32 + 1`.
//!
//! Elements are stored as any `u64` congruent to them, not necessarily smaller
//! than `p`, and reduced to canonical form only when compared or serialized.
//! Reduction uses `2^64 = 2^32 - 1 (mod p)` and `2^96 = -1 (mod p)`.
//!
//! The arithmetic is ported from Plonky2's `plonky2_field` and `plonky2_util`
//! crates (<https://github.com/0xPolygonZero/plonky2>), Copyright (c) 2022 The
//! Plonky2 Authors, licensed under MIT or Apache-2.0.

#[cfg(target_arch = "x86_64")]
pub mod avx512;
pub mod poseidon;

use core::{
    convert::TryInto,
    iter::{Product, Sum},
};
use std::io::{self, Read, Write};

use ff::{Field, FromUniformBytes, PrimeField, WithSmallOrderMulGroup};
use rand_core::RngCore;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, ConstantTimeLess, CtOption};

use crate::{
    ff_ext::{ExtensionField, Legendre, WithExtension},
    serde_traits::SerdeObject,
};

/// The modulus `p = 2^64 - 2^32 + 1`.
const MODULUS: u64 = 0xffff_ffff_0000_0001;

/// `2^64 - p = 2^32 - 1`, which is `2^64 mod p`.
const EPSILON: u64 = 0xffff_ffff;

/// An element of the Goldilocks field.
#[derive(Clone, Copy, Default)]
#[repr(transparent)]
pub struct Goldilocks(u64);

impl core::fmt::Debug for Goldilocks {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "0x{:016x}", self.to_canonical_u64())
    }
}

impl PartialEq for Goldilocks {
    fn eq(&self, other: &Self) -> bool {
        self.to_canonical_u64() == other.to_canonical_u64()
    }
}

impl Eq for Goldilocks {}

impl PartialOrd for Goldilocks {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Goldilocks {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.to_canonical_u64().cmp(&other.to_canonical_u64())
    }
}

impl core::hash::Hash for Goldilocks {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.to_canonical_u64())
    }
}

/// Tells the compiler that `p` holds.
#[inline(always)]
fn assume(p: bool) {
    debug_assert!(p);
    if !p {
        unsafe { core::hint::unreachable_unchecked() }
    }
}

/// A hint to compile the enclosing branch as a branch.
#[inline(always)]
fn branch_hint() {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!("", options(nomem, nostack, preserves_flags));
    }
}

/// `x + y`, possibly not canonical, assuming `x + y < 2^64 + p`.
#[inline(always)]
#[cfg(target_arch = "x86_64")]
unsafe fn add_no_canonicalize_trashing_input(x: u64, y: u64) -> u64 {
    let res_wrapped: u64;
    let adjustment: u64;
    unsafe {
        core::arch::asm!(
            "add {0}, {1}",
            // The carry flag is set iff the addition overflowed, and then
            // `sbb` sets the low 32 bits of {1} to 1 and zeroes the high ones,
            // giving EPSILON, or 0 otherwise.
            "sbb {1:e}, {1:e}",
            inlateout(reg) x => res_wrapped,
            inlateout(reg) y => adjustment,
            options(pure, nomem, nostack),
        )
    };
    assume(x != 0 || (res_wrapped == y && adjustment == 0));
    assume(y != 0 || (res_wrapped == x && adjustment == 0));
    res_wrapped + adjustment
}

/// `x + y`, possibly not canonical, assuming `x + y < 2^64 + p`.
#[inline(always)]
#[cfg(not(target_arch = "x86_64"))]
unsafe fn add_no_canonicalize_trashing_input(x: u64, y: u64) -> u64 {
    let (res_wrapped, carry) = x.overflowing_add(y);
    res_wrapped + EPSILON * (carry as u64)
}

impl Goldilocks {
    /// The canonical representative of `self`, in `[0, p)`.
    #[inline]
    pub const fn to_canonical_u64(&self) -> u64 {
        if self.0 >= MODULUS {
            self.0 - MODULUS
        } else {
            self.0
        }
    }

    /// Reduces `x < 2^64` modulo `p`.
    const fn from_u64_reduced(x: u64) -> Self {
        Self(if x >= MODULUS { x - MODULUS } else { x })
    }

    /// Reduces `x < 2^128` modulo `p`, possibly not to canonical form.
    #[inline]
    fn reduce128(x: u128) -> Self {
        let (x_lo, x_hi) = (x as u64, (x >> 64) as u64);
        let (x_hi_hi, x_hi_lo) = (x_hi >> 32, x_hi & EPSILON);

        // x = x_lo + 2^64 x_hi_lo + 2^96 x_hi_hi = x_lo + EPSILON x_hi_lo - x_hi_hi.
        let (mut t0, borrow) = x_lo.overflowing_sub(x_hi_hi);
        if borrow {
            branch_hint(); // A borrow is exceedingly rare.
            t0 -= EPSILON; // Cannot underflow.
        }
        let t1 = x_hi_lo * EPSILON;
        Self(unsafe { add_no_canonicalize_trashing_input(t0, t1) })
    }

    /// Reduces `x_lo + 2^64 x_hi` modulo `p`, possibly not to canonical form.
    #[inline(always)]
    fn reduce96(x_lo: u64, x_hi: u32) -> Self {
        Self(unsafe { add_no_canonicalize_trashing_input(x_lo, x_hi as u64 * EPSILON) })
    }

    /// Reduces `x_lo + 2^128 x_hi` modulo `p`, possibly not to canonical form,
    /// assuming it is smaller than `2^160 - 2^128 + 2^96`.
    #[inline(always)]
    unsafe fn reduce160(x_lo: u128, x_hi: u32) -> Self {
        let x_hi = (x_lo >> 96) as u64 + ((x_hi as u64) << 32);
        let x_mid = (x_lo >> 64) as u32;
        let x_lo = x_lo as u64;
        let (mut t0, borrow) = x_lo.overflowing_sub(x_hi);
        if borrow {
            branch_hint();
            t0 -= EPSILON;
        }
        let t1 = (x_mid as u64) * EPSILON;
        Self(unsafe { add_no_canonicalize_trashing_input(t0, t1) })
    }

    /// Addition modulo `p`.
    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        let (sum, over) = self.0.overflowing_add(rhs.0);
        let (mut sum, over) = sum.overflowing_add((over as u64) * EPSILON);
        if over {
            // A double overflow requires both inputs to be above p.
            assume(self.0 > MODULUS && rhs.0 > MODULUS);
            branch_hint();
            sum += EPSILON;
        }
        Self(sum)
    }

    /// Subtraction modulo `p`.
    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        let (diff, under) = self.0.overflowing_sub(rhs.0);
        let (mut diff, under) = diff.overflowing_sub((under as u64) * EPSILON);
        if under {
            // A double underflow requires `self < EPSILON - 1` and `rhs > p`.
            assume(self.0 < EPSILON - 1 && rhs.0 > MODULUS);
            branch_hint();
            diff -= EPSILON;
        }
        Self(diff)
    }

    /// Negation modulo `p`.
    #[inline]
    pub fn neg(&self) -> Self {
        Self(match self.to_canonical_u64() {
            0 => 0,
            x => MODULUS - x,
        })
    }

    /// Multiplication modulo `p`.
    #[inline]
    pub fn mul(&self, rhs: &Self) -> Self {
        Self::reduce128(self.0 as u128 * rhs.0 as u128)
    }

    /// `self^(2^n) · tail`.
    #[inline(always)]
    fn exp_acc(self, n: usize, tail: Self) -> Self {
        (0..n).fold(self, |x, _| x.square()) * tail
    }
}

crate::impl_binops_calls!(Goldilocks);
crate::impl_binops_additive!(Goldilocks, Goldilocks);
crate::impl_binops_multiplicative!(Goldilocks, Goldilocks);

impl<T: core::borrow::Borrow<Goldilocks>> Sum<T> for Goldilocks {
    fn sum<I: Iterator<Item = T>>(iter: I) -> Self {
        iter.fold(Self::ZERO, |acc, x| acc + x.borrow())
    }
}

impl<T: core::borrow::Borrow<Goldilocks>> Product<T> for Goldilocks {
    fn product<I: Iterator<Item = T>>(iter: I) -> Self {
        iter.fold(Self::ONE, |acc, x| acc * x.borrow())
    }
}

impl ConstantTimeEq for Goldilocks {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.to_canonical_u64().ct_eq(&other.to_canonical_u64())
    }
}

impl ConditionallySelectable for Goldilocks {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self(u64::conditional_select(&a.0, &b.0, choice))
    }
}

impl From<u64> for Goldilocks {
    fn from(x: u64) -> Self {
        Self::from_u64_reduced(x)
    }
}

impl From<bool> for Goldilocks {
    fn from(b: bool) -> Self {
        Self(b as u64)
    }
}

impl Field for Goldilocks {
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);

    fn random(mut rng: impl RngCore) -> Self {
        Self::reduce128(rng.next_u64() as u128 | (rng.next_u64() as u128) << 64)
    }

    fn square(&self) -> Self {
        self.mul(self)
    }

    fn double(&self) -> Self {
        self.add(self)
    }

    /// `self^(p - 2)` with 72 multiplications, as in Plonky2 (adapted there
    /// from Winterfell). `p - 2` is `1^31 0 1^32` in binary.
    fn invert(&self) -> CtOption<Self> {
        let x = *self;
        let t2 = x.square() * x;
        let t3 = t2.square() * x;
        let t6 = t3.exp_acc(3, t3);
        let t12 = t6.exp_acc(6, t6);
        let t24 = t12.exp_acc(12, t12);
        let t30 = t24.exp_acc(6, t6);
        let t31 = t30.square() * x;
        let t63 = t31.exp_acc(32, t31);
        CtOption::new(t63.square() * x, !self.is_zero())
    }

    fn sqrt_ratio(num: &Self, div: &Self) -> (Choice, Self) {
        ff::helpers::sqrt_ratio_generic(num, div)
    }

    fn sqrt(&self) -> CtOption<Self> {
        // (t - 1) / 2, where p - 1 = 2^32 t.
        ff::helpers::sqrt_tonelli_shanks(self, [0x7fff_ffff])
    }
}

impl PrimeField for Goldilocks {
    type Repr = [u8; 8];

    const MODULUS: &'static str = "0xffffffff00000001";
    const NUM_BITS: u32 = 64;
    const CAPACITY: u32 = 63;
    const TWO_INV: Self = Self(0x7fff_ffff_8000_0001);
    const MULTIPLICATIVE_GENERATOR: Self = Self(7);
    const S: u32 = 32;
    const ROOT_OF_UNITY: Self = Self(0x1856_29dc_da58_878c);
    const ROOT_OF_UNITY_INV: Self = Self(0x76b6_b635_b6fc_8719);
    const DELTA: Self = Self(0xaa5b_2509_f86b_b4d4);

    fn from_repr(repr: [u8; 8]) -> CtOption<Self> {
        let x = u64::from_le_bytes(repr);
        CtOption::new(Self(x), x.ct_lt(&MODULUS))
    }

    fn to_repr(&self) -> [u8; 8] {
        self.to_canonical_u64().to_le_bytes()
    }

    fn is_odd(&self) -> Choice {
        Choice::from((self.to_canonical_u64() & 1) as u8)
    }
}

impl WithSmallOrderMulGroup<3> for Goldilocks {
    const ZETA: Self = Self(0xffff_fffe_0000_0001);
}

/// Reduces the 512-bit little-endian integer `bytes` modulo `p`.
impl FromUniformBytes<64> for Goldilocks {
    fn from_uniform_bytes(bytes: &[u8; 64]) -> Self {
        let two_64 = Self(EPSILON);
        bytes.rchunks_exact(8).fold(Self::ZERO, |acc, limb| {
            acc * two_64 + Self::from(u64::from_le_bytes(limb.try_into().unwrap()))
        })
    }
}

impl Legendre for Goldilocks {
    fn legendre(&self) -> i64 {
        match self.pow_vartime([(MODULUS - 1) / 2]).to_canonical_u64() {
            0 => 0,
            1 => 1,
            _ => -1,
        }
    }
}

impl SerdeObject for Goldilocks {
    fn from_raw_bytes_unchecked(bytes: &[u8]) -> Self {
        Self(u64::from_le_bytes(bytes.try_into().unwrap()))
    }

    fn from_raw_bytes(bytes: &[u8]) -> Option<Self> {
        Self::from_repr(bytes.try_into().ok()?).into()
    }

    fn to_raw_bytes(&self) -> Vec<u8> {
        self.to_repr().to_vec()
    }

    fn read_raw_unchecked<R: Read>(reader: &mut R) -> Self {
        let mut bytes = [0u8; 8];
        reader.read_exact(&mut bytes).expect("Expected 8 bytes.");
        Self::from_raw_bytes_unchecked(&bytes)
    }

    fn read_raw<R: Read>(reader: &mut R) -> io::Result<Self> {
        let mut bytes = [0u8; 8];
        reader.read_exact(&mut bytes)?;
        Self::from_raw_bytes(&bytes)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "non-canonical element"))
    }

    fn write_raw<W: Write>(&self, writer: &mut W) -> io::Result<()> {
        writer.write_all(&self.to_raw_bytes())
    }
}

/// The quadratic extension `F_p[X] / (X^2 - 7)` of [`Goldilocks`], whose
/// elements `c0 + c1 X` have coordinates `(c0, c1)`.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct GoldilocksExt2 {
    /// The coordinate of `1`.
    pub c0: Goldilocks,
    /// The coordinate of `X`.
    pub c1: Goldilocks,
}

/// `X^2 = W`, a quadratic non-residue of [`Goldilocks`].
const W: Goldilocks = Goldilocks(7);

impl GoldilocksExt2 {
    /// Addition.
    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            c0: self.c0.add(&rhs.c0),
            c1: self.c1.add(&rhs.c1),
        }
    }

    /// Subtraction.
    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            c0: self.c0.sub(&rhs.c0),
            c1: self.c1.sub(&rhs.c1),
        }
    }

    /// Negation.
    pub fn neg(&self) -> Self {
        Self {
            c0: self.c0.neg(),
            c1: self.c1.neg(),
        }
    }

    /// Multiplication, with a single reduction per coordinate, as in Plonky2.
    #[inline]
    pub fn mul(&self, rhs: &Self) -> Self {
        const _: () = assert!(W.0 == 7);
        let (a0, a1) = (self.c0.0 as u128, self.c1.0 as u128);
        let (b0, b1) = (rhs.c0.0 as u128, rhs.c1.0 as u128);

        // a0 b0 + 7 a1 b1, over 160 bits.
        let a1b1 = a1 * b1;
        let (seven, borrow) = (a1b1 << 3).overflowing_sub(a1b1);
        let hi = (a1b1 >> 125) as u32 - borrow as u32;
        let (lo, carry) = seven.overflowing_add(a0 * b0);
        let c0 = unsafe { Goldilocks::reduce160(lo, hi + carry as u32) };

        // a0 b1 + a1 b0, over 129 bits.
        let (lo, carry) = (a0 * b1).overflowing_add(a1 * b0);
        let c1 = unsafe { Goldilocks::reduce160(lo, carry as u32) };
        Self { c0, c1 }
    }

    /// The square root of `self`, if any, in variable time.
    fn sqrt_vartime(&self) -> Option<Self> {
        let sqrt = |x: Goldilocks| Option::<Goldilocks>::from(x.sqrt());
        if self.c1 == Goldilocks::ZERO {
            // c0 is either a square, or W times a square.
            return match sqrt(self.c0) {
                Some(c0) => Some(Self {
                    c0,
                    c1: Goldilocks::ZERO,
                }),
                None => sqrt(self.c0 * W.invert().unwrap()).map(|c1| Self {
                    c0: Goldilocks::ZERO,
                    c1,
                }),
            };
        }
        // (x0 + x1 X)^2 = c0 + c1 X iff x0^2 + W x1^2 = c0 and 2 x0 x1 = c1, so
        // x0^2 = (c0 ± sqrt(c0^2 - W c1^2)) / 2.
        let norm = sqrt(self.c0.square() - W * self.c1.square())?;
        let x0 = sqrt((self.c0 + norm) * Goldilocks::TWO_INV)
            .or_else(|| sqrt((self.c0 - norm) * Goldilocks::TWO_INV))?;
        let x1 = self.c1 * x0.double().invert().unwrap();
        let root = Self { c0: x0, c1: x1 };
        (root.square() == *self).then_some(root)
    }
}

crate::impl_binops_calls!(GoldilocksExt2);
crate::impl_binops_additive!(GoldilocksExt2, GoldilocksExt2);
crate::impl_binops_multiplicative!(GoldilocksExt2, GoldilocksExt2);
crate::impl_binops_multiplicative!(GoldilocksExt2, Goldilocks);

impl core::ops::Mul<&Goldilocks> for &GoldilocksExt2 {
    type Output = GoldilocksExt2;

    fn mul(self, rhs: &Goldilocks) -> GoldilocksExt2 {
        GoldilocksExt2 {
            c0: self.c0 * rhs,
            c1: self.c1 * rhs,
        }
    }
}

impl<T: core::borrow::Borrow<GoldilocksExt2>> Sum<T> for GoldilocksExt2 {
    fn sum<I: Iterator<Item = T>>(iter: I) -> Self {
        iter.fold(Self::ZERO, |acc, x| acc + x.borrow())
    }
}

impl<T: core::borrow::Borrow<GoldilocksExt2>> Product<T> for GoldilocksExt2 {
    fn product<I: Iterator<Item = T>>(iter: I) -> Self {
        iter.fold(Self::ONE, |acc, x| acc * x.borrow())
    }
}

impl ConstantTimeEq for GoldilocksExt2 {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.c0.ct_eq(&other.c0) & self.c1.ct_eq(&other.c1)
    }
}

impl ConditionallySelectable for GoldilocksExt2 {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            c0: Goldilocks::conditional_select(&a.c0, &b.c0, choice),
            c1: Goldilocks::conditional_select(&a.c1, &b.c1, choice),
        }
    }
}

impl From<u64> for GoldilocksExt2 {
    fn from(x: u64) -> Self {
        Goldilocks::from(x).into()
    }
}

impl From<Goldilocks> for GoldilocksExt2 {
    fn from(c0: Goldilocks) -> Self {
        Self {
            c0,
            c1: Goldilocks::ZERO,
        }
    }
}

impl Field for GoldilocksExt2 {
    const ZERO: Self = Self {
        c0: Goldilocks::ZERO,
        c1: Goldilocks::ZERO,
    };
    const ONE: Self = Self {
        c0: Goldilocks::ONE,
        c1: Goldilocks::ZERO,
    };

    fn random(mut rng: impl RngCore) -> Self {
        Self {
            c0: Goldilocks::random(&mut rng),
            c1: Goldilocks::random(&mut rng),
        }
    }

    fn square(&self) -> Self {
        self.mul(self)
    }

    fn double(&self) -> Self {
        self.add(self)
    }

    fn invert(&self) -> CtOption<Self> {
        // (c0 + c1 X)^{-1} = (c0 - c1 X) / (c0^2 - W c1^2).
        let norm = self.c0.square() - W * self.c1.square();
        norm.invert().map(|inv| Self {
            c0: self.c0 * inv,
            c1: -self.c1 * inv,
        })
    }

    /// Variable time.
    fn sqrt_ratio(num: &Self, div: &Self) -> (Choice, Self) {
        // 1 + 3X is not a square, as its norm 1 - 63 is not a square in F.
        const NON_SQUARE: GoldilocksExt2 = GoldilocksExt2 {
            c0: Goldilocks(1),
            c1: Goldilocks(3),
        };
        if div.is_zero_vartime() {
            return (num.is_zero(), Self::ZERO);
        }
        let a = *num * div.invert().unwrap();
        match a.sqrt_vartime() {
            Some(root) => (Choice::from(1), root),
            None => (Choice::from(0), (a * NON_SQUARE).sqrt_vartime().unwrap()),
        }
    }
}

impl ExtensionField<Goldilocks> for GoldilocksExt2 {
    const DEGREE: usize = 2;

    fn coord(&self, i: usize) -> Goldilocks {
        [self.c0, self.c1][i]
    }

    fn from_coords(coords: &[Goldilocks]) -> Self {
        let [c0, c1] = coords.try_into().expect("GoldilocksExt2 has 2 coordinates");
        Self { c0, c1 }
    }
}

impl WithExtension for Goldilocks {
    type Ext = GoldilocksExt2;
}

#[cfg(test)]
mod test {
    use super::*;
    crate::field_testing_suite!(Goldilocks, "field_arithmetic");
    crate::field_testing_suite!(Goldilocks, "conversion");
    crate::field_testing_suite!(Goldilocks, "serdeobject");
    crate::field_testing_suite!(Goldilocks, "quadratic_residue");
    crate::field_testing_suite!(Goldilocks, "constants");
    crate::field_testing_suite!(Goldilocks, "sqrt");
    crate::field_testing_suite!(Goldilocks, "zeta");
    crate::field_testing_suite!(Goldilocks, "from_uniform_bytes", 64);

    mod ext2 {
        use super::super::GoldilocksExt2;
        crate::field_testing_suite!(GoldilocksExt2, "field_arithmetic");
    }

    #[test]
    fn test_ext2_sqrt_and_scalar_mul() {
        use rand_core::OsRng;
        for _ in 0..10_000 {
            let a = GoldilocksExt2::random(OsRng);
            let root = a.square().sqrt().unwrap();
            assert!(root == a || root == -a);
            let s = Goldilocks::random(OsRng);
            assert_eq!(a * s, a * GoldilocksExt2::from(s));
        }
        let x = GoldilocksExt2::from_coords(&[Goldilocks::ZERO, Goldilocks::ONE]);
        assert_eq!(x.square(), GoldilocksExt2::from(W));
        assert!(bool::from(GoldilocksExt2::from(W).sqrt().is_some()));
    }

    #[test]
    fn test_arithmetic_edge_cases() {
        let p = MODULUS as u128;
        let values = [
            0,
            1,
            2,
            EPSILON - 1,
            EPSILON,
            EPSILON + 1,
            MODULUS - 2,
            MODULUS - 1,
            // Non-canonical representatives.
            MODULUS,
            MODULUS + 1,
            u64::MAX - 1,
            u64::MAX,
        ];
        for &a in &values {
            for &b in &values {
                let (x, y) = (Goldilocks(a), Goldilocks(b));
                let (a, b) = (a as u128, b as u128);
                assert_eq!((x + y).to_canonical_u64() as u128, (a + b) % p);
                assert_eq!((x - y).to_canonical_u64() as u128, (a + 2 * p - b) % p);
                assert_eq!((-x).to_canonical_u64() as u128, (2 * p - a) % p);
                assert_eq!(x == y, a % p == b % p);
                let (u, v) = (
                    GoldilocksExt2 { c0: x, c1: y },
                    GoldilocksExt2 { c0: y, c1: x },
                );
                assert_eq!(
                    (u * v).c0.to_canonical_u64() as u128,
                    (a * b % p + 7 * (b * a % p)) % p
                );
                assert_eq!(
                    (u * v).c1.to_canonical_u64() as u128,
                    (a * a % p + b * b % p) % p
                );
                assert_eq!((x * y).to_canonical_u64() as u128, (a * b) % p);
            }
        }
    }
}
