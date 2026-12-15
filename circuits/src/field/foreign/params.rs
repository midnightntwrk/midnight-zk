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

//! Foreign-field arithmetic parameters for different emulation scenarios.
//!
//! All the emulation parameters from this file were generated using
//! [scripts/foreign_params_gen.py].

use std::{fmt::Debug, ops::Rem};

#[cfg(feature = "dev-curves")]
use midnight_curves::bn256;
use midnight_curves::{k256, p256};
use num_bigint::{BigInt, BigInt as BI, ToBigInt};
use num_traits::{One, Signed};

use crate::{CircuitField, ecc::curves::CircuitCurve};

/// Trait for configuring a (foreign) FieldChip. These parameters need to be
/// manually optimized for each emulation of field K over native field F.
/// These parameters were generated with our script:
/// `scripts/foreign_params_gen.py`.
pub trait FieldEmulationParams<F: CircuitField, K: CircuitField>:
    Default + Clone + Debug + PartialEq + Eq
{
    /// The logarithm in base 2 (bit length) of the base in which we represent
    /// integers modulo the emulated modulus.
    /// The actual base is 2 powered to this constant.
    const LOG2_BASE: u32;

    /// The number of limbs used to represent a emulated field element.
    /// It must hold base^NB_LIMBS >= emulated_modulus.
    const NB_LIMBS: u32;

    /// Vector of powers of the base, used for the foreign-field identities.
    /// The i-th element must be congruent to base^i modulo the emulated
    /// modulus.
    fn base_powers() -> Vec<BI> {
        let two = BI::from(2);
        let m = &K::modulus().to_bigint().unwrap();
        (0..Self::NB_LIMBS)
            .map(|i| two.pow(Self::LOG2_BASE * i).rem(m))
            .collect::<Vec<_>>()
    }

    /// Vector of powers of the base, used for the foreign-field identities.
    /// The (i * nb_limbs + j)-th element must be congruent to base^(i+j) modulo
    /// the emulated modulus.
    fn double_base_powers() -> Vec<BI> {
        let two = BI::from(2);
        let m = &K::modulus().to_bigint().unwrap();
        (0..Self::NB_LIMBS)
            .flat_map(|i| {
                (0..Self::NB_LIMBS)
                    .map(|j| two.pow(Self::LOG2_BASE * (i + j)).rem(m))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
    }

    /// Auxiliary moduli used in the identities. They should be as large as
    /// possible, to maximize their contribution to the lcm bound.
    /// On the other hand, they cannot be excessively large, in order to
    /// guarantee no wrap-around (modulo the native modulus) in the equations.
    fn moduli() -> Vec<BI>;

    /// A bound on the maximum size of the absolute value of limb bounds for
    /// non-well-formed emulated field elements. If such bound is exceeded, the
    /// normalization function can no longer be applied.
    /// We set this value to be base^2 by default. This value is guaranteed to
    /// be supported with the same moduli as those used for the multiplication
    /// gate. Another good choice for this value would be the largest possible
    /// value that allows us to implement the normalization gate with only
    /// one extra auxiliary modulus.
    fn max_limb_bound() -> BI {
        BI::from(2).pow(2 * Self::LOG2_BASE)
    }

    /// Log2 of the limb size of range-checks. This value is different and
    /// independent of base, the size of ModArith limbs.
    const RC_LIMB_SIZE: u32;
}

/// An auxiliary modulus of a field emulation, with the powers of the base
/// reduced modulo it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuxiliaryModulus {
    /// The auxiliary modulus.
    pub modulus: BI,
    /// [`EmulationConstants::base_powers`] reduced modulo `modulus`: the i-th
    /// element is `(B^i mod q) mod modulus`, where `B` is the base and `q` the
    /// emulated modulus. Both reductions are needed, see
    /// <https://eprint.iacr.org/2025/695.pdf>.
    pub base_powers: Vec<BI>,
    /// [`EmulationConstants::double_base_powers`] reduced modulo `modulus`:
    /// the (i * nb_limbs + j)-th element is `(B^(i+j) mod q) mod modulus`.
    pub double_base_powers: Vec<BI>,
}

/// The constants of the identities that emulate a field `K` with parameters
/// `P`. They only depend on `K` and `P`, so a field chip computes them once
/// and its gates share them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmulationConstants {
    /// The emulated modulus.
    pub modulus: BI,
    /// [`FieldEmulationParams::base_powers`], reduced modulo `modulus` by its
    /// default implementation: the i-th element is `B^i mod modulus`, where
    /// `B` is the base.
    pub base_powers: Vec<BI>,
    /// [`FieldEmulationParams::double_base_powers`], reduced modulo `modulus`
    /// by its default implementation: the (i * nb_limbs + j)-th element is
    /// `B^(i+j) mod modulus`.
    pub double_base_powers: Vec<BI>,
    /// [`FieldEmulationParams::moduli`], with the powers modulo each of them.
    pub auxiliary: Vec<AuxiliaryModulus>,
}

impl EmulationConstants {
    /// Computes the constants of the emulation of `K` over `F` with
    /// parameters `P`.
    pub fn new<F, K, P>() -> Self
    where
        F: CircuitField,
        K: CircuitField,
        P: FieldEmulationParams<F, K>,
    {
        let base_powers = P::base_powers();
        let double_base_powers = P::double_base_powers();
        let reduce = |powers: &[BI], mj: &BI| powers.iter().map(|b| b.rem(mj)).collect();
        let auxiliary = (P::moduli().into_iter())
            .map(|mj| AuxiliaryModulus {
                base_powers: reduce(&base_powers, &mj),
                double_base_powers: reduce(&double_base_powers, &mj),
                modulus: mj,
            })
            .collect();
        EmulationConstants {
            modulus: K::modulus().to_bigint().unwrap(),
            base_powers,
            double_base_powers,
            auxiliary,
        }
    }
}

/// Sanity checks on the parameters for the FieldChip to be sound.
pub(crate) fn check_params<F, K, P>()
where
    F: CircuitField,
    K: CircuitField,
    P: FieldEmulationParams<F, K>,
{
    let m = &K::modulus().to_bigint().unwrap();
    let base = BI::from(2).pow(P::LOG2_BASE);
    let nb_limbs = P::NB_LIMBS;

    // The integer represented by limbs [x0, ..., x_{n-1}] is 1 + sum_i base^i xi

    assert!(*m > BI::one());
    assert!(base > BI::one());

    // Assert that we can encode any integer in [Z_m] with [nb_limbs] limbs of size
    // [base].
    assert!(BI::pow(&base, nb_limbs) >= *m);

    let base_powers = P::base_powers();
    let double_base_powers = P::double_base_powers();

    assert_eq!(base_powers.len(), nb_limbs as usize);
    assert_eq!(double_base_powers.len(), (nb_limbs * nb_limbs) as usize);

    let expected_powers = (0..nb_limbs).map(|i| BI::pow(&base, i).rem(m));
    let expected_double_powers = (0..nb_limbs)
        .flat_map(|i| (0..nb_limbs).map(|j| BI::pow(&base, i + j).rem(m)).collect::<Vec<_>>());

    // Check that the powers in ModAP are congruent to the expected powers modulo m.
    base_powers
        .iter()
        .chain(double_base_powers.iter())
        .zip(expected_powers.chain(expected_double_powers))
        .for_each(|(b, e)| {
            // The assertion on the base powers being negative can be removed if we
            // generalize the way upper-bounds are computed. ATM they are simply computed by
            // considering the integer represented with all limbs set to (base-1).
            assert!(!BI::is_negative(b));
            assert_eq!(b.rem(m), e.rem(m))
        });
}

/// MultiEmulationParams.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct MultiEmulationParams {}

/// Implement FieldEmulationParams for any curve that can emulate itself through
/// MultiEmulationParams.
impl<C> FieldEmulationParams<C::ScalarField, C::Base> for C
where
    MultiEmulationParams: FieldEmulationParams<C::ScalarField, C::Base>,
    C: CircuitCurve + Default,
{
    const LOG2_BASE: u32 = MultiEmulationParams::LOG2_BASE;

    const NB_LIMBS: u32 = MultiEmulationParams::NB_LIMBS;

    fn moduli() -> Vec<BigInt> {
        MultiEmulationParams::moduli()
    }

    const RC_LIMB_SIZE: u32 = MultiEmulationParams::RC_LIMB_SIZE;
}

/*
====================================================
Emulated: Secp256k1's Base field

Native fields supported:
 - BN254's Scalar field
 - BLS12-381's Scalar field
====================================================
*/

/// Secp256k1's Base field over BN254's Scalar field.
#[cfg(feature = "dev-curves")]
impl FieldEmulationParams<bn256::Fr, k256::Fp> for MultiEmulationParams {
    const LOG2_BASE: u32 = 64;
    const NB_LIMBS: u32 = 4;
    fn moduli() -> Vec<BigInt> {
        vec![BigInt::from(2).pow(128)]
    }
    const RC_LIMB_SIZE: u32 = 16;
}

/// Secp256k1's Base field over BLS12-381's Scalar field.
impl FieldEmulationParams<midnight_curves::Fq, k256::Fp> for MultiEmulationParams {
    const LOG2_BASE: u32 = 64;
    const NB_LIMBS: u32 = 4;
    fn moduli() -> Vec<BigInt> {
        vec![BigInt::from(2).pow(128)]
    }
    const RC_LIMB_SIZE: u32 = 16;
}

/*
====================================================
Emulated: Secp256k1's Scalar field

Native fields supported:
 - BN254's Scalar field
 - BLS12-381's Scalar field
====================================================
*/

/// Secp256k1's Scalar field over BN254's Scalar field.
#[cfg(feature = "dev-curves")]
impl FieldEmulationParams<bn256::Fr, k256::Fq> for MultiEmulationParams {
    const LOG2_BASE: u32 = 52;
    const NB_LIMBS: u32 = 5;
    fn moduli() -> Vec<BigInt> {
        vec![BigInt::from(2).pow(141)]
    }
    const RC_LIMB_SIZE: u32 = 14;
}

/// Secp256k1's Scalar field over BLS12-381's Scalar field.
impl FieldEmulationParams<midnight_curves::Fq, k256::Fq> for MultiEmulationParams {
    const LOG2_BASE: u32 = 64;
    const NB_LIMBS: u32 = 4;
    fn moduli() -> Vec<BigInt> {
        vec![
            BigInt::from(2).pow(118),
            BigInt::from(2).pow(118) - BigInt::one(),
        ]
    }
    const RC_LIMB_SIZE: u32 = 17;
}

/*
====================================================
Emulated: Secp256r1's Base field

Native fields supported:
 - BLS12-381's Scalar field
====================================================
*/

/// Secp256r1's Base field over BLS12-381's Scalar field.
impl FieldEmulationParams<midnight_curves::Fq, p256::Fp> for MultiEmulationParams {
    const LOG2_BASE: u32 = 64;
    const NB_LIMBS: u32 = 4;
    fn moduli() -> Vec<BigInt> {
        vec![
            BigInt::from(2).pow(118),
            BigInt::from(2).pow(118) - BigInt::from(270),
        ]
    }
    const RC_LIMB_SIZE: u32 = 17;
}

/*
====================================================
Emulated: Secp256r1's Scalar field

Native fields supported:
 - BLS12-381's Scalar field
====================================================
*/

/// Secp256r1's Scalar field over BLS12-381's Scalar field.
impl FieldEmulationParams<midnight_curves::Fq, p256::Fq> for MultiEmulationParams {
    const LOG2_BASE: u32 = 64;
    const NB_LIMBS: u32 = 4;
    fn moduli() -> Vec<BigInt> {
        vec![
            BigInt::from(2).pow(118),
            BigInt::from(2).pow(118) - BigInt::one(),
        ]
    }
    const RC_LIMB_SIZE: u32 = 17;
}

/*
====================================================
Emulated: BLS12-381's Base field

Native fields supported:
 - BLS12-381's Scalar field
====================================================
*/

/// BLS12-381's Base field over BLS12-381's Scalar field.
impl FieldEmulationParams<midnight_curves::Fq, midnight_curves::Fp> for MultiEmulationParams {
    const LOG2_BASE: u32 = 56;
    const NB_LIMBS: u32 = 7;
    fn moduli() -> Vec<BigInt> {
        vec![
            BigInt::from(2).pow(134),
            BigInt::from(2).pow(134) - BigInt::from(1),
        ]
    }
    const RC_LIMB_SIZE: u32 = 15;
}

/*
====================================================
Emulated: BN254's Base field

Native fields supported:
 - BLS12-381's Scalar field
 - BN254's Scalar field
====================================================
*/

/// BN254's Base field over BLS12-381's Scalar field.
#[cfg(feature = "dev-curves")]
impl FieldEmulationParams<midnight_curves::Fq, bn256::Fq> for MultiEmulationParams {
    const LOG2_BASE: u32 = 52;
    const NB_LIMBS: u32 = 5;
    fn moduli() -> Vec<BigInt> {
        vec![BigInt::from(2).pow(142)]
    }
    const RC_LIMB_SIZE: u32 = 14;
}

/// BN254's Base field over BN254's Scalar field.
#[cfg(feature = "dev-curves")]
impl FieldEmulationParams<bn256::Fr, bn256::Fq> for MultiEmulationParams {
    const LOG2_BASE: u32 = 52;
    const NB_LIMBS: u32 = 5;
    fn moduli() -> Vec<BigInt> {
        vec![BigInt::from(2).pow(141)]
    }
    const RC_LIMB_SIZE: u32 = 14;
}

/*
====================================================
Emulated: BLS12-381's Scalar field

Native fields supported:
 - BLS12-381's Scalar field (for tests only)
====================================================
*/

/// BLS12-381's Scalar field over BLS12-381's Scalar field.
impl FieldEmulationParams<midnight_curves::Fq, midnight_curves::Fq> for MultiEmulationParams {
    const LOG2_BASE: u32 = 52;
    const NB_LIMBS: u32 = 5;
    fn moduli() -> Vec<BigInt> {
        vec![BigInt::from(2).pow(142)]
    }
    const RC_LIMB_SIZE: u32 = 14;
}

/*
====================================================
Emulated: Curve25519's Base field

Native fields supported:
 - BLS12-381's Scalar field
====================================================
*/

/// Curve25519's Base field over BLS12-381's Scalar field.
impl FieldEmulationParams<midnight_curves::Fq, midnight_curves::curve25519::Fp>
    for MultiEmulationParams
{
    const LOG2_BASE: u32 = 64;
    const NB_LIMBS: u32 = 4;
    fn moduli() -> Vec<BigInt> {
        vec![BigInt::from(2).pow(128)]
    }
    const RC_LIMB_SIZE: u32 = 16;
}

/*
====================================================
Emulated: Curve25519's Scalar field

Native fields supported:
 - BLS12-381's Scalar field
====================================================
*/

/// Curve25519's Scalar field over BLS12-381's Scalar field.
impl FieldEmulationParams<midnight_curves::Fq, midnight_curves::curve25519::Scalar>
    for MultiEmulationParams
{
    const LOG2_BASE: u32 = 51;
    const NB_LIMBS: u32 = 5;
    fn moduli() -> Vec<BigInt> {
        vec![BigInt::from(2).pow(146)]
    }
    const RC_LIMB_SIZE: u32 = 17;
}
