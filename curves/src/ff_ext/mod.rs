//! Field extension traits and utilities.

pub mod inverse;
pub mod jacobi;

use ff::{Field, PrimeField};
use group::{ScalarMul, ScalarMulOwned};
use subtle::{Choice, ConstantTimeEq};

/// A finite extension of the field `F`, of degree [`DEGREE`](Self::DEGREE),
/// with a fixed basis `e_0 = 1, e_1, ..., e_{DEGREE-1}` over `F`.
pub trait ExtensionField<F: Field>: Field + From<F> + ScalarMul<F> + ScalarMulOwned<F> {
    /// The degree of the extension.
    const DEGREE: usize;

    /// The `i`-th coordinate of `self` in the basis of the extension.
    fn coord(&self, i: usize) -> F;

    /// The element of coordinates `coords`, of length [`DEGREE`](Self::DEGREE).
    fn from_coords(coords: &[F]) -> Self;
}

/// Every field is an extension of degree 1 of itself.
impl<F: Field> ExtensionField<F> for F {
    const DEGREE: usize = 1;

    fn coord(&self, i: usize) -> F {
        assert_eq!(i, 0, "a field has a single coordinate over itself");
        *self
    }

    fn from_coords(coords: &[F]) -> Self {
        assert_eq!(
            coords.len(),
            1,
            "a field has a single coordinate over itself"
        );
        coords[0]
    }
}

/// A prime field together with the extension its proofs draw challenges from.
pub trait WithExtension: PrimeField {
    /// The field of the challenges.
    type Ext: ExtensionField<Self> + From<u64>;
}

impl WithExtension for crate::Fq {
    type Ext = Self;
}

#[cfg(any(test, feature = "dev-curves"))]
impl WithExtension for crate::bn256::Fr {
    type Ext = Self;
}

/// Legendre symbol trait for computing quadratic residuosity.
pub trait Legendre {
    /// Compute the Legendre symbol of this field element.
    ///
    /// Returns:
    /// * 1 if this element is a quadratic residue
    /// * -1 if this element is a quadratic non-residue
    /// * 0 if this element is zero
    fn legendre(&self) -> i64;

    /// Returns `Choice(1)` if this element is a quadratic non-residue.
    #[inline(always)]
    fn ct_quadratic_non_residue(&self) -> Choice {
        self.legendre().ct_eq(&-1)
    }

    /// Returns `Choice(1)` if this element is a quadratic residue.
    /// Note: 0 is considered a quadratic residue.
    #[inline(always)]
    fn ct_quadratic_residue(&self) -> Choice {
        // The legendre symbol returns 0 for 0
        // and 1 for quadratic residues,
        // we consider 0 a square hence quadratic residue.
        self.legendre().ct_ne(&-1)
    }
}

#[macro_export]
macro_rules! extend_field_legendre {
    ($field:ident ) => {
        impl $crate::ff_ext::Legendre for $field {
            #[inline(always)]
            fn legendre(&self) -> i64 {
                self.jacobi()
            }
        }
    };
}
