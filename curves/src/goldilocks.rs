//! The Goldilocks field, of prime order `p = 2^64 - 2^32 + 1`.
//!
//! Elements are stored in canonical form, as a `u64` smaller than `p`.
//! Reduction uses `2^64 = 2^32 - 1 (mod p)` and `2^96 = -1 (mod p)`.

use core::{
    convert::TryInto,
    iter::{Product, Sum},
};
use std::io::{self, Read, Write};

use ff::{Field, FromUniformBytes, PrimeField, WithSmallOrderMulGroup};
use rand_core::RngCore;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, ConstantTimeLess, CtOption};

use crate::{ff_ext::Legendre, serde_traits::SerdeObject};

/// The modulus `p = 2^64 - 2^32 + 1`.
const MODULUS: u64 = 0xffff_ffff_0000_0001;

/// `2^64 - p = 2^32 - 1`, which is `2^64 mod p`.
const EPSILON: u64 = 0xffff_ffff;

/// An element of the Goldilocks field.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Goldilocks(u64);

impl core::fmt::Debug for Goldilocks {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "0x{:016x}", self.0)
    }
}

impl Goldilocks {
    /// The canonical representative of `self`, in `[0, p)`.
    pub const fn to_canonical_u64(&self) -> u64 {
        self.0
    }

    /// Reduces `x < 2^64` modulo `p`.
    const fn from_u64_reduced(x: u64) -> Self {
        Self(if x >= MODULUS { x - MODULUS } else { x })
    }

    /// Reduces `x < 2^128` modulo `p`.
    const fn reduce128(x: u128) -> Self {
        let (x_lo, x_hi) = (x as u64, (x >> 64) as u64);
        let (x_hi_hi, x_hi_lo) = (x_hi >> 32, x_hi & EPSILON);

        // x = x_lo + 2^64 x_hi_lo + 2^96 x_hi_hi = x_lo + EPSILON x_hi_lo - x_hi_hi.
        let (mut t0, borrow) = x_lo.overflowing_sub(x_hi_hi);
        if borrow {
            t0 = t0.wrapping_sub(EPSILON);
        }
        let (t1, carry) = t0.overflowing_add(x_hi_lo * EPSILON);
        Self::from_u64_reduced(t1.wrapping_add(EPSILON * carry as u64))
    }

    /// Addition modulo `p`.
    pub const fn add(&self, rhs: &Self) -> Self {
        let (sum, carry) = self.0.overflowing_add(rhs.0);
        if carry {
            // sum + 2^64 = sum + EPSILON, which is below p as both inputs are.
            Self(sum + EPSILON)
        } else {
            Self::from_u64_reduced(sum)
        }
    }

    /// Subtraction modulo `p`.
    pub const fn sub(&self, rhs: &Self) -> Self {
        let (diff, borrow) = self.0.overflowing_sub(rhs.0);
        Self(if borrow { diff - EPSILON } else { diff })
    }

    /// Negation modulo `p`.
    pub const fn neg(&self) -> Self {
        Self(if self.0 == 0 { 0 } else { MODULUS - self.0 })
    }

    /// Multiplication modulo `p`.
    pub const fn mul(&self, rhs: &Self) -> Self {
        Self::reduce128(self.0 as u128 * rhs.0 as u128)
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
        self.0.ct_eq(&other.0)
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

    fn invert(&self) -> CtOption<Self> {
        CtOption::new(self.pow_vartime([MODULUS - 2]), !self.is_zero())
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
        self.0.to_le_bytes()
    }

    fn is_odd(&self) -> Choice {
        Choice::from((self.0 & 1) as u8)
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
        match self.pow_vartime([(MODULUS - 1) / 2]).0 {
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
        ];
        for &a in &values {
            for &b in &values {
                let (x, y) = (Goldilocks(a), Goldilocks(b));
                let (a, b) = (a as u128, b as u128);
                assert_eq!((x + y).0 as u128, (a + b) % p);
                assert_eq!((x - y).0 as u128, (a + p - b) % p);
                assert_eq!((x * y).0 as u128, (a * b) % p);
            }
        }
    }
}
