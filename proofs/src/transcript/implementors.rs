use std::{io, io::Read};

use blake2b_simd::{Params, State as Blake2bState};
use ff::{FromUniformBytes, PrimeField};
use group::GroupEncoding;
#[cfg(feature = "dev-curves")]
use midnight_curves::{
    bn256::{Fr, G1},
    goldilocks::{Goldilocks, GoldilocksExt2},
};

use crate::transcript::{
    BLAKE2B_PREFIX_CHALLENGE, BLAKE2B_PREFIX_COMMON, FieldEncoding, HashToField, Hashable,
    Sampleable, TranscriptHash,
};

impl TranscriptHash for Blake2bState {
    type Input = Vec<u8>;
    type Output = Vec<u8>;

    fn init() -> Self {
        Params::new().hash_length(64).key(b"Domain separator for transcript").to_state()
    }

    fn absorb(&mut self, input: &Self::Input) {
        self.update(&[BLAKE2B_PREFIX_COMMON]);
        self.update(input);
    }

    fn squeeze(&mut self) -> Self::Output {
        self.update(&[BLAKE2B_PREFIX_CHALLENGE]);
        self.finalize().as_bytes().to_vec()
    }
}

/// Custom Blake2b-256 transcript hash that accumulates data in a `Vec<u8>`
/// and resets to the hash output on squeeze, keeping the state compact.
///
/// This is designed for on-chain verification (e.g. Cardano/Plutus), where
/// blake2b-256 is available as a native built-in and memory efficiency matters.
///
/// Only BLS12-381 types (`G1Projective`, `Fq`) implement `Hashable` and
/// `Sampleable` for this hash, as it targets the Midnight proof system.
#[derive(Clone, Debug)]
pub struct Blake2b256 {
    transcript_data: Vec<u8>,
}

impl TranscriptHash for Blake2b256 {
    type Input = Vec<u8>;
    type Output = Vec<u8>;

    fn init() -> Self {
        Self {
            transcript_data: vec![],
        }
    }

    fn absorb(&mut self, input: &Self::Input) {
        self.transcript_data.extend_from_slice(input);
    }

    fn squeeze(&mut self) -> Self::Output {
        let h = Params::new().hash_length(32).hash(&self.transcript_data);
        let result = h.as_bytes().to_vec();
        self.transcript_data = result.clone();
        result
    }
}

impl<T: TranscriptHash<Input = Vec<u8>>> Hashable<T> for u32 {
    fn to_input(&self) -> Vec<u8> {
        self.to_le_bytes().to_vec()
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.to_le_bytes().to_vec()
    }

    fn read(buffer: &mut impl Read) -> io::Result<Self> {
        let mut bytes = [0u8; 4];
        buffer.read_exact(&mut bytes)?;
        Ok(u32::from_le_bytes(bytes))
    }
}

#[cfg(feature = "dev-curves")]
impl Hashable<Blake2bState> for G1 {
    /// Converts it to compressed form in bytes
    fn to_input(&self) -> Vec<u8> {
        Hashable::to_bytes(self)
    }

    fn to_bytes(&self) -> Vec<u8> {
        <Self as GroupEncoding>::to_bytes(self).as_ref().to_vec()
    }

    fn read(buffer: &mut impl Read) -> io::Result<Self> {
        let mut bytes = <Self as GroupEncoding>::Repr::default();

        buffer.read_exact(bytes.as_mut())?;

        Option::from(Self::from_bytes(&bytes))
            .ok_or_else(|| io::Error::other("Invalid BN point encoding in proof"))
    }
}

// //////////////////////////////////////////////////////////
// /// Implementation of Hashable for BLS12-381 with Blake //
// //////////////////////////////////////////////////////////

impl<H: TranscriptHash<Input = Vec<u8>>> Hashable<H> for midnight_curves::G1Projective {
    /// Converts it to compressed form in bytes
    fn to_input(&self) -> Vec<u8> {
        Hashable::<H>::to_bytes(self)
    }

    fn to_bytes(&self) -> Vec<u8> {
        <Self as GroupEncoding>::to_bytes(self).as_ref().to_vec()
    }

    fn read(buffer: &mut impl Read) -> io::Result<Self> {
        let mut bytes = <Self as GroupEncoding>::Repr::default();

        buffer.read_exact(bytes.as_mut())?;

        Option::from(Self::from_bytes(&bytes))
            .ok_or_else(|| io::Error::other("Invalid BLS12-381 point encoding in proof"))
    }
}

/// WARNING: With a 32-byte hash output and a 255-bit scalar field, the
/// statistical distance to uniform is not negligible, some field elements are
/// about twice as likely as others. This is acceptable for Fiat-Shamir but
/// would not be for applications requiring near-uniform sampling.
impl Sampleable<Blake2b256> for midnight_curves::Fq {
    fn sample(hash_output: Vec<u8>) -> Self {
        assert_eq!(hash_output.len(), 32);
        let mut bytes = [0u8; 64];
        bytes[..32].copy_from_slice(&hash_output);
        midnight_curves::Fq::from_uniform_bytes(&bytes)
    }
}

/// Implements [`FieldEncoding`] for prime fields, as their canonical
/// representation, and [`HashToField`] as their `FromUniformBytes<64>`.
macro_rules! impl_prime_field_encoding {
    ($($field:ty),*) => {$(
        impl FieldEncoding for $field {
            const ENCODED_LEN: usize = core::mem::size_of::<<$field as PrimeField>::Repr>();

            fn encode(&self) -> Vec<u8> {
                self.to_repr().as_ref().to_vec()
            }

            fn decode(bytes: &[u8]) -> Option<Self> {
                Self::from_repr(bytes.try_into().ok()?).into()
            }
        }

        impl HashToField for $field {
            fn hash_to_field(bytes: &[u8; 64]) -> Self {
                <Self as FromUniformBytes<64>>::from_uniform_bytes(bytes)
            }
        }
    )*};
}

impl_prime_field_encoding!(midnight_curves::Fq);
#[cfg(feature = "dev-curves")]
impl_prime_field_encoding!(Fr, Goldilocks);

/// The coordinates' encodings, concatenated.
#[cfg(feature = "dev-curves")]
impl FieldEncoding for GoldilocksExt2 {
    const ENCODED_LEN: usize = 2 * Goldilocks::ENCODED_LEN;

    fn encode(&self) -> Vec<u8> {
        [self.c0.encode(), self.c1.encode()].concat()
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        let (c0, c1) = bytes.split_at_checked(Goldilocks::ENCODED_LEN)?;
        Some(GoldilocksExt2 {
            c0: Goldilocks::decode(c0)?,
            c1: Goldilocks::decode(c1)?,
        })
    }
}

/// Each coordinate is hashed from 32 of the bytes, which leaves a bias of at
/// most `2^-192` per coordinate.
#[cfg(feature = "dev-curves")]
impl HashToField for GoldilocksExt2 {
    fn hash_to_field(bytes: &[u8; 64]) -> Self {
        let coord = |half: &[u8]| {
            let mut wide = [0u8; 64];
            wide[..32].copy_from_slice(half);
            Goldilocks::hash_to_field(&wide)
        };
        GoldilocksExt2 {
            c0: coord(&bytes[..32]),
            c1: coord(&bytes[32..]),
        }
    }
}

impl<H: TranscriptHash<Input = Vec<u8>>, F: FieldEncoding> Hashable<H> for F {
    fn to_input(&self) -> Vec<u8> {
        self.encode()
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.encode()
    }

    fn read(buffer: &mut impl Read) -> io::Result<Self> {
        let mut bytes = vec![0u8; F::ENCODED_LEN];
        buffer.read_exact(&mut bytes)?;
        F::decode(&bytes).ok_or_else(|| io::Error::other("Invalid field element encoding in proof"))
    }
}

impl<F: FieldEncoding + HashToField> Sampleable<Blake2bState> for F {
    fn sample(hash_output: Vec<u8>) -> Self {
        let bytes: [u8; 64] = hash_output.try_into().expect("Blake2b output is not 64 bytes");
        F::hash_to_field(&bytes)
    }
}
