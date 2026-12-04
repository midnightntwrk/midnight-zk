// This file is part of MIDNIGHT-ZK.
// Copyright (C) Midnight Foundation
// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// You may not use this file except in compliance with the License.
// You may obtain a copy of the License at
// http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Circuit-compatible prime field trait.
//!
//! This module defines [`CircuitField`], a trait that extends
//! [`ff::PrimeField`] with integer conversion methods required for limb
//! decomposition and foreign field arithmetic. It also provides generic access
//! to modulus fields.

use std::ops::{Index, RangeTo};

use ff::PrimeField;
use num_bigint::BigUint;

/// A prime field suitable for use in a circuit, as the native field or
/// emulated.
///
/// Extends [`PrimeField`] with integer conversion methods required for limb
/// decomposition and foreign field arithmetic.
///
/// Implementations must handle endianness internally - callers should not need
/// to know whether the underlying field uses little-endian or big-endian
/// representation.
pub trait CircuitField: PrimeField {
    /// Byte length of the field representation.
    const NUM_BYTES: usize;

    /// Fixed-size byte array for the field representation, typically `[u8;
    /// NUM_BYTES]`.
    type Bytes: Copy
        + Send
        + Sync
        + 'static
        + AsRef<[u8]>
        + AsMut<[u8]>
        + Index<usize, Output = u8>
        + Index<RangeTo<usize>, Output = [u8]>;

    /// Converts the field element to a [`BigUint`].
    ///
    /// The returned value is in the canonical range `[0, modulus)`.
    fn to_biguint(&self) -> BigUint;

    /// Creates a field element from a [`BigUint`].
    ///
    /// Returns `None` if the value is not in the canonical range `[0,
    /// modulus)`. This method does **not** perform modular reduction.
    fn from_biguint(n: &BigUint) -> Option<Self>;

    /// Returns the prime field modulus as a [`BigUint`].
    fn modulus() -> BigUint {
        (-Self::ONE).to_biguint() + 1u64
    }

    /// Converts the field element to little-endian bytes.
    ///
    /// The output length is Self::NUM_BYTES.
    fn to_bytes_le(&self) -> Self::Bytes;

    /// Converts the field element to big-endian bytes.
    ///
    /// The output length is Self::NUM_BYTES.
    fn to_bytes_be(&self) -> Self::Bytes;

    /// Creates a field element from little-endian bytes.
    /// Needs to receive excatly Self::NUM_BYTES.
    ///
    /// Returns `None` if the value is not in the canonical range `[0,
    /// modulus)`.
    fn from_bytes_le(bytes: &[u8]) -> Option<Self>;

    /// Creates a field element from big-endian bytes.
    /// Needs to receive exactly Self::NUM_BYTES.
    ///
    /// Returns `None` if the value is not in the canonical range `[0,
    /// modulus)`.
    fn from_bytes_be(bytes: &[u8]) -> Option<Self> {
        let mut bytes_le: Vec<u8> = bytes.into();
        bytes_le.reverse();
        Self::from_bytes_le(&bytes_le)
    }

    /// Decomposes the field element into exactly `nb_bits` little-endian bits,
    /// padding with trailing zeros if necessary.
    ///
    /// Returns `None` if `nb_bits` is zero or if the element does not fit in
    /// `nb_bits` bits.
    fn try_to_bits_le(&self, nb_bits: usize) -> Option<Vec<bool>> {
        if nb_bits == 0 {
            return None;
        }
        let mut all_bits = self.all_bits_le();
        // The value must fit within `nb_bits` bits.
        if all_bits.get(nb_bits..).is_some_and(|high| high.iter().any(|b| *b)) {
            return None;
        }
        all_bits.resize(nb_bits, false);
        Some(all_bits)
    }

    /// Decomposes the field element into little-endian bits.
    ///
    /// - If `nb_bits = None`, the output has as many bits as necessary to
    ///   represent the element, but no more. Zero needs 1 bit.
    /// - If `nb_bits` is provided, the output has the specified length,
    ///   possibly with trailing zeros.
    ///
    /// # Panics
    ///
    /// If the element does not fit in `nb_bits` bits when such argument is
    /// provided. Use [Self::try_to_bits_le] for a fallible version.
    fn to_bits_le(&self, nb_bits: Option<usize>) -> Vec<bool> {
        match nb_bits {
            Some(n) => self
                .try_to_bits_le(n)
                .unwrap_or_else(|| panic!("field element does not fit in {n} bits")),
            None => {
                // Strip trailing zeros. Keep at least one bit (zero is [false], not an empty
                // vec).
                let all_bits = self.all_bits_le();
                let len = all_bits.iter().rposition(|b| *b).unwrap_or(0);
                all_bits[..=len].to_vec()
            }
        }
    }

    /// Creates a field element from a little-endian bitstring.
    ///
    /// The input may have fewer bits than `Self::NUM_BITS`; missing high bits
    /// are treated as zero.
    ///
    /// Returns `None` if `bits.len() > Self::NUM_BITS`, or if the encoded value
    /// is not in the canonical range `[0, modulus)`.
    fn try_from_bits_le(bits: &[bool]) -> Option<Self> {
        if bits.len() as u32 > Self::NUM_BITS {
            return None;
        }
        let mut bytes = vec![0u8; Self::NUM_BYTES];
        for (i, chunk) in bits.chunks(8).enumerate() {
            bytes[i] = chunk
                .iter()
                .enumerate()
                .fold(0u8, |acc, (j, b)| acc + if *b { 1 << j } else { 0 });
        }
        Self::from_bytes_le(&bytes)
    }

    /// Creates a field element from a little-endian bitstring.
    ///
    /// The input may have fewer bits than `Self::NUM_BITS`; missing high bits
    /// are treated as zero.
    ///
    /// # Panics
    ///
    /// If `bits.len() > Self::NUM_BITS`, or if the encoded value is not in the
    /// canonical range `[0, modulus)`. Use [Self::try_from_bits_le] for a
    /// fallible version.
    fn from_bits_le(bits: &[bool]) -> Self {
        Self::try_from_bits_le(bits).expect("bits do not encode a canonical field element")
    }

    /// All the bits of the field representation, in little-endian order. The
    /// output has length `8 * Self::NUM_BYTES`.
    fn all_bits_le(&self) -> Vec<bool> {
        self.to_bytes_le()
            .as_ref()
            .iter()
            .flat_map(|byte| (0..8).map(move |j| byte & (1 << j) != 0))
            .collect()
    }
}

// Macros for implementing CircuitField for LE and BE fields
// =========================================================

macro_rules! impl_circuit_field_le {
    ($field:ty, $repr_size:expr) => {
        impl CircuitField for $field {
            const NUM_BYTES: usize = $repr_size;
            type Bytes = [u8; $repr_size];

            fn to_biguint(&self) -> BigUint {
                BigUint::from_bytes_le(self.to_repr().as_ref())
            }

            fn from_biguint(n: &BigUint) -> Option<Self> {
                let bytes = n.to_bytes_le();
                if bytes.len() > $repr_size {
                    return None;
                }
                let mut padded = [0u8; $repr_size];
                padded[..bytes.len()].copy_from_slice(&bytes);
                Self::from_repr(padded.into()).into()
            }

            fn from_bytes_le(bytes: &[u8]) -> Option<Self> {
                let mut repr = [0u8; $repr_size];
                repr.copy_from_slice(bytes);
                <$field as PrimeField>::from_repr(repr.into()).into_option()
            }

            fn to_bytes_le(&self) -> Self::Bytes {
                let mut bytes = [0u8; $repr_size];
                bytes.copy_from_slice(self.to_repr().as_ref());
                bytes
            }

            fn to_bytes_be(&self) -> Self::Bytes {
                let mut bytes = [0u8; $repr_size];
                bytes.copy_from_slice(self.to_repr().as_ref());
                bytes.reverse();
                bytes
            }
        }
    };
}

macro_rules! impl_circuit_field_be {
    ($field:ty, $repr_size:expr) => {
        impl CircuitField for $field {
            const NUM_BYTES: usize = $repr_size;
            type Bytes = [u8; $repr_size];

            fn to_biguint(&self) -> BigUint {
                BigUint::from_bytes_be(self.to_repr().as_ref())
            }

            fn from_biguint(n: &BigUint) -> Option<Self> {
                let bytes = n.to_bytes_be();
                if bytes.len() > $repr_size {
                    return None;
                }
                // Big-endian: pad on the left (high bytes).
                let mut padded = [0u8; $repr_size];
                padded[$repr_size - bytes.len()..].copy_from_slice(&bytes);
                Self::from_repr(padded.into()).into()
            }

            fn from_bytes_le(bytes: &[u8]) -> Option<Self> {
                let mut repr = [0u8; $repr_size];
                repr.copy_from_slice(&bytes);
                repr.reverse();
                <$field as PrimeField>::from_repr(repr.into()).into_option()
            }

            fn to_bytes_le(&self) -> Self::Bytes {
                let mut bytes = [0u8; $repr_size];
                bytes.copy_from_slice(self.to_repr().as_ref());
                bytes.reverse();
                bytes
            }

            fn to_bytes_be(&self) -> Self::Bytes {
                let mut bytes = [0u8; $repr_size];
                bytes.copy_from_slice(self.to_repr().as_ref());
                bytes
            }
        }
    };
}

// Implementations for BLS12-381 fields
// =====================================

// Jubjub scalar field (Fr) - 252 bits, 32 bytes.
impl_circuit_field_le!(midnight_curves::Fr, 32);

// BLS12-381 scalar field, Jubjub base field (Fq) - 255 bits, 32 bytes.
impl_circuit_field_le!(midnight_curves::Fq, 32);

// BLS12-381 base field (Fp) - 381 bits, 48 bytes.
impl_circuit_field_le!(midnight_curves::Fp, 48);

// Implementations for k256 (secp256k1) fields
// =============================================

// k256 base field (Fp) - 256 bits, 32 bytes, BE repr.
impl_circuit_field_be!(midnight_curves::k256::Fp, 32);

// k256 scalar field (Fq) - 256 bits, 32 bytes, BE repr.
impl_circuit_field_be!(midnight_curves::k256::Fq, 32);

// Implementations for p256 (secp256r1) fields
// ============================================

// p256 base field (Fp) - 256 bits, 32 bytes, BE repr.
impl_circuit_field_be!(midnight_curves::p256::Fp, 32);

// p256 scalar field (Fq) - 256 bits, 32 bytes, BE repr.
impl_circuit_field_be!(midnight_curves::p256::Fq, 32);

// Implementations for curve25519 fields
// =====================================

// curve25519 base field (Fp) - 255 bits, 32 bytes.
impl_circuit_field_le!(midnight_curves::curve25519::Fp, 32);

// curve25519 scalar field (Fq) - 252 bits, 32 bytes.
impl_circuit_field_le!(midnight_curves::curve25519::Scalar, 32);

// Implementations for BN256 fields
// ====================================

// BN256 base field (Fq) - 254 bits, 32 bytes.
#[cfg(feature = "dev-curves")]
impl_circuit_field_le!(midnight_curves::bn256::Fq, 32);

// BN256 scalar field (Fr) - 254 bits, 32 bytes.
#[cfg(feature = "dev-curves")]
impl_circuit_field_le!(midnight_curves::bn256::Fr, 32);

// Goldilocks field - 64 bits, 8 bytes.
#[cfg(feature = "dev-curves")]
impl_circuit_field_le!(midnight_curves::goldilocks::Goldilocks, 8);

#[cfg(test)]
mod tests {
    use ff::Field;
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    use super::*;

    type F = midnight_curves::Fq;

    #[test]
    fn test_biguint_roundtrip() {
        let mut rng = ChaCha8Rng::seed_from_u64(0xCAFE);

        for _ in 0..100 {
            let fe = F::random(&mut rng);
            let big = fe.to_biguint();
            let recovered = F::from_biguint(&big).unwrap();
            assert_eq!(fe, recovered);
        }
    }

    #[test]
    fn test_modulus_rejected() {
        let modulus = F::modulus();
        assert!(F::from_biguint(&modulus).is_none());

        let too_large = &modulus + 1u64;
        assert!(F::from_biguint(&too_large).is_none());
    }

    #[test]
    fn test_zero() {
        let zero = F::ZERO;
        let big = zero.to_biguint();
        assert_eq!(big, BigUint::from(0u64));

        let recovered = F::from_biguint(&big).unwrap();
        assert_eq!(zero, recovered);
    }

    #[test]
    fn test_one() {
        let one = F::ONE;
        let big = one.to_biguint();
        assert_eq!(big, BigUint::from(1u64));

        let recovered = F::from_biguint(&big).unwrap();
        assert_eq!(one, recovered);
    }

    #[test]
    fn test_bytes_le_roundtrip() {
        let mut rng = ChaCha8Rng::seed_from_u64(0xBEEF);

        for _ in 0..100 {
            let fe = F::random(&mut rng);
            let bytes = fe.to_bytes_le();
            assert_eq!(bytes.len(), 32); // BLS12-381 scalar is 255 bits = 32 bytes.
            let recovered = F::from_bytes_le(&bytes).unwrap();
            assert_eq!(fe, recovered);
        }
    }

    #[test]
    fn test_bits_le_roundtrip() {
        let mut rng = ChaCha8Rng::seed_from_u64(0xFACE);

        for _ in 0..100 {
            let fe = F::random(&mut rng);
            let bits = fe.to_bits_le(None);
            let recovered = F::from_bits_le(&bits);
            assert_eq!(fe, recovered);
        }

        // Fixed-width variant.
        for _ in 0..100 {
            let fe = F::random(&mut rng);
            let bits = fe.to_bits_le(Some(F::NUM_BITS as usize));
            assert_eq!(bits.len(), F::NUM_BITS as usize);
            let recovered = F::from_bits_le(&bits);
            assert_eq!(fe, recovered);
        }

        // Zero roundtrips and produces a single `false` bit.
        let bits = F::ZERO.to_bits_le(None);
        assert_eq!(bits, vec![false]);
        assert_eq!(F::from_bits_le(&bits), F::ZERO);

        // One roundtrips and produces a single `true` bit.
        let bits = F::ONE.to_bits_le(None);
        assert_eq!(bits, vec![true]);
        assert_eq!(F::from_bits_le(&bits), F::ONE);
    }

    #[test]
    fn test_bytes_be_roundtrip() {
        let mut rng = ChaCha8Rng::seed_from_u64(0xDEAD);

        for _ in 0..100 {
            let fe = F::random(&mut rng);
            let bytes = fe.to_bytes_be();
            assert_eq!(bytes.len(), 32);
            let recovered = F::from_bytes_be(&bytes).unwrap();
            assert_eq!(fe, recovered);
        }
    }
}
