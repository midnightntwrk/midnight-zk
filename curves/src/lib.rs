//! # `blstrs`
//!
//! An implementation of the BLS12-381 pairing-friendly elliptic curve
//! construction.

#![deny(clippy::perf, clippy::correctness)]
#![allow(clippy::many_single_char_names)]
#![allow(clippy::wrong_self_convention)]

#[cfg(not(target_endian = "little"))]
compile_error!("blstrs is only supported on little endian architectures");

#[macro_use]
mod arithmetic;

#[macro_use]
mod macros;

mod curve;
pub mod ff_ext;
pub mod fft;
pub mod msm;
pub mod serde;
pub mod serde_traits;

// Production curves (always available)
pub mod bls12_381;
mod jubjub;
pub mod k256;
pub mod p256;

pub mod curve25519;

// Development/testing curves (feature-gated)
#[cfg(any(test, feature = "dev-curves"))]
pub mod bn256;

#[cfg(any(test, feature = "dev-curves"))]
pub mod goldilocks;

// Re-exports for production curves
pub use bls12_381::{
    A, B, Bls12, Fp, Fq, G1Affine, G1Projective, G2Affine, G2Prepared, G2Projective, Gt,
    MillerLoopResult,
};
pub use curve::{Coordinates, CurveAffine, CurveExt, FieldInto};
pub use jubjub::*;
// // Re-export pairing library for compatibility with halo2 ecosystem
pub use pairing;

#[cfg(test)]
pub mod tests;
