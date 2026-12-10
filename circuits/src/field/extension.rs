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

//! Arithmetic over the extension [`WithExtension::Ext`] of the native field,
//! whose elements are assigned as their coordinates over the native field.

use std::{
    fmt::Debug,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
};

use ff::Field;
use midnight_curves::ff_ext::{ExtensionField, WithExtension};
use midnight_proofs::{
    circuit::{Layouter, Value},
    plonk::{Advice, Column, ConstraintSystem, Constraints, Error, Selector},
    poly::Rotation,
};

use crate::{
    CircuitField,
    field::{AssignedNative, NativeGadget},
    instructions::{
        ArithInstructions, AssertionInstructions, AssignmentInstructions, ControlFlowInstructions,
    },
    types::{AssignedBit, InnerValue},
};

/// An assigned element of `F::Ext`: its coordinates over `F`.
#[derive(Clone, Debug)]
pub struct AssignedExt<F: CircuitField>(pub Vec<AssignedNative<F>>);

impl<F: CircuitField + WithExtension> InnerValue for AssignedExt<F> {
    type Element = F::Ext;

    fn value(&self) -> Value<F::Ext> {
        let coords: Value<Vec<F>> = Value::from_iter(self.0.iter().map(|c| c.value().copied()));
        coords.map(|c| F::Ext::from_coords(&c))
    }
}

/// Gates for products in `F::Ext` in one row: the coordinates of `a`, of `b`
/// and of `a · b`, on disjoint groups of columns, so that products in turns
/// over the groups share rows.
#[derive(Clone, Debug)]
pub struct ExtMulConfig {
    slots: Vec<(Vec<Column<Advice>>, Selector)>,
}

impl ExtMulConfig {
    /// A gate on every `3 · F::Ext::DEGREE` columns of `advice`, which must
    /// have equality enabled.
    pub fn configure<F: CircuitField + WithExtension>(
        meta: &mut ConstraintSystem<F>,
        advice: &[Column<Advice>],
    ) -> Self {
        let d = F::Ext::DEGREE;
        // table[j][l]: the coordinates of `e_j · e_l`.
        let table: Vec<_> = (0..d).map(|j| ExtChip::<F>::scaled_basis(unit::<F>(j))).collect();
        let slots = (advice.chunks_exact(3 * d))
            .map(|advice| {
                let selector = meta.selector();
                meta.create_gate("extension product", |meta| {
                    let v: Vec<_> =
                        advice.iter().map(|c| meta.query_advice(*c, Rotation::cur())).collect();
                    let ids = (0..d).map(|i| {
                        (0..d).flat_map(|j| (0..d).map(move |l| (j, l))).fold(
                            v[2 * d + i].clone(),
                            |acc, (j, l)| match table[j][l][i] {
                                c if c == F::ZERO => acc,
                                c => acc - v[j].clone() * v[d + l].clone() * c,
                            },
                        )
                    });
                    Constraints::with_selector(selector, ids.collect::<Vec<_>>())
                });
                (advice.to_vec(), selector)
            })
            .collect();
        ExtMulConfig { slots }
    }
}

/// The basis element `e_j` of `F::Ext`.
fn unit<F: CircuitField + WithExtension>(j: usize) -> F::Ext {
    let mut coords = vec![F::ZERO; F::Ext::DEGREE];
    coords[j] = F::ONE;
    F::Ext::from_coords(&coords)
}

/// A chip for arithmetic over `F::Ext`, on top of a [`NativeGadget`], with
/// products in one row if it has an [`ExtMulConfig`].
#[derive(Clone, Debug)]
pub struct ExtChip<F: CircuitField> {
    native: NativeGadget<F>,
    /// The gadgets of the arithmetic of each coordinate, `native` if none.
    coordinates: Vec<NativeGadget<F>>,
    mul: Option<ExtMulConfig>,
    /// The number of products so far, which picks the group of the next.
    products: Arc<AtomicUsize>,
}

impl<F: CircuitField + WithExtension> ExtChip<F> {
    /// The chip operating with `native`.
    pub fn new(native: &NativeGadget<F>) -> Self {
        ExtChip {
            native: native.clone(),
            coordinates: vec![],
            mul: None,
            products: Arc::default(),
        }
    }

    /// The chip operating with `native`, with products in the gate `mul`.
    pub fn with_mul(native: &NativeGadget<F>, mul: &ExtMulConfig) -> Self {
        ExtChip {
            native: native.clone(),
            coordinates: vec![],
            mul: Some(mul.clone()),
            products: Arc::default(),
        }
    }

    /// The chip with the arithmetic of coordinate `i` on `coordinates[i]`,
    /// whose cells must be in columns with equality enabled.
    pub fn with_coordinate_natives(mut self, coordinates: Vec<NativeGadget<F>>) -> Self {
        self.coordinates = coordinates;
        self
    }

    /// The gadget of the arithmetic of coordinate `i`.
    fn coordinate(&self, i: usize) -> &NativeGadget<F> {
        self.coordinates.get(i).unwrap_or(&self.native)
    }

    /// The product of `x` and `y` in the gate `config`.
    fn mul_in_gate(
        &self,
        layouter: &mut impl Layouter<F>,
        config: &ExtMulConfig,
        x: &AssignedExt<F>,
        y: &AssignedExt<F>,
    ) -> Result<AssignedExt<F>, Error> {
        let d = F::Ext::DEGREE;
        let turn = self.products.fetch_add(1, Ordering::Relaxed);
        let (advice, selector) = &config.slots[turn % config.slots.len()];
        let product = x.value().zip(y.value()).map(|(x, y)| x * y);
        layouter.assign_region(
            || "extension product",
            |mut region| {
                selector.enable(&mut region, 0)?;
                for (cell, col) in x.0.iter().chain(&y.0).zip(advice) {
                    cell.copy_advice(|| "factor", &mut region, *col, 0)?;
                }
                let coords = (0..d).map(|i| {
                    let v = product.map(|p| p.coord(i));
                    let cell = region.assign_advice(|| "product", advice[2 * d + i], 0, || v)?;
                    Ok(AssignedNative::from_cell(cell))
                });
                Ok(AssignedExt(coords.collect::<Result<_, Error>>()?))
            },
        )
    }

    /// The underlying native gadget.
    pub fn native(&self) -> &NativeGadget<F> {
        &self.native
    }

    /// The element of the base field `x`, embedded.
    pub fn embed(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedNative<F>,
    ) -> Result<AssignedExt<F>, Error> {
        let zero = self.native.assign_fixed(layouter, F::ZERO)?;
        let mut coords = vec![zero; F::Ext::DEGREE];
        coords[0] = x.clone();
        Ok(AssignedExt(coords))
    }

    /// The coordinates of `c · e_j`, for every basis element `e_j`.
    fn scaled_basis(c: F::Ext) -> Vec<Vec<F>> {
        (0..F::Ext::DEGREE)
            .map(|j| {
                let e = c * unit::<F>(j);
                (0..F::Ext::DEGREE).map(|i| e.coord(i)).collect()
            })
            .collect()
    }
}

impl<F: CircuitField + WithExtension> AssignmentInstructions<F, AssignedExt<F>> for ExtChip<F> {
    fn assign(
        &self,
        layouter: &mut impl Layouter<F>,
        value: Value<F::Ext>,
    ) -> Result<AssignedExt<F>, Error> {
        let coords: Vec<_> = (0..F::Ext::DEGREE).map(|i| value.map(|v| v.coord(i))).collect();
        Ok(AssignedExt(self.native.assign_many(layouter, &coords)?))
    }

    fn assign_fixed(
        &self,
        layouter: &mut impl Layouter<F>,
        constant: F::Ext,
    ) -> Result<AssignedExt<F>, Error> {
        let coords: Vec<_> = (0..F::Ext::DEGREE).map(|i| constant.coord(i)).collect();
        Ok(AssignedExt(
            self.native.assign_many_fixed(layouter, &coords)?,
        ))
    }

    fn as_constant(&self, x: &AssignedExt<F>) -> Option<F::Ext> {
        let coords = x.0.iter().map(|c| self.native.as_constant(c)).collect::<Option<Vec<_>>>()?;
        Some(F::Ext::from_coords(&coords))
    }
}

impl<F: CircuitField + WithExtension> AssertionInstructions<F, AssignedExt<F>> for ExtChip<F> {
    fn assert_equal(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedExt<F>,
        y: &AssignedExt<F>,
    ) -> Result<(), Error> {
        (x.0.iter().zip(&y.0)).try_for_each(|(a, b)| self.native.assert_equal(layouter, a, b))
    }

    fn assert_not_equal(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedExt<F>,
        y: &AssignedExt<F>,
    ) -> Result<(), Error> {
        let diff = self.sub(layouter, x, y)?;
        self.inv(layouter, &diff).map(|_| ())
    }

    fn assert_equal_to_fixed(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedExt<F>,
        constant: F::Ext,
    ) -> Result<(), Error> {
        (x.0.iter().enumerate()).try_for_each(|(i, a)| {
            self.native.assert_equal_to_fixed(layouter, a, constant.coord(i))
        })
    }

    fn assert_not_equal_to_fixed(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedExt<F>,
        constant: F::Ext,
    ) -> Result<(), Error> {
        let diff = self.add_constant(layouter, x, -constant)?;
        self.inv(layouter, &diff).map(|_| ())
    }
}

impl<F: CircuitField + WithExtension> ArithInstructions<F, AssignedExt<F>> for ExtChip<F> {
    fn linear_combination(
        &self,
        layouter: &mut impl Layouter<F>,
        terms: &[(F::Ext, AssignedExt<F>)],
        constant: F::Ext,
    ) -> Result<AssignedExt<F>, Error> {
        let scaled: Vec<_> = terms.iter().map(|(c, _)| Self::scaled_basis(*c)).collect();
        let coords = (0..F::Ext::DEGREE).map(|i| {
            let native_terms: Vec<_> = (terms.iter().zip(&scaled))
                .flat_map(|((_, x), s)| {
                    x.0.iter().enumerate().map(move |(j, x_j)| (s[j][i], x_j.clone()))
                })
                .filter(|(c, _)| *c != F::ZERO)
                .collect();
            self.coordinate(i)
                .linear_combination(layouter, &native_terms, constant.coord(i))
        });
        Ok(AssignedExt(coords.collect::<Result<_, _>>()?))
    }

    /// Every coordinate of the product is accumulated over one row per product
    /// of coordinates `x_j · y_l` it depends on.
    fn mul(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedExt<F>,
        y: &AssignedExt<F>,
        multiplying_constant: Option<F::Ext>,
    ) -> Result<AssignedExt<F>, Error> {
        let k = multiplying_constant.unwrap_or(F::Ext::ONE);
        if let Some(c) = self.as_constant(x) {
            return self.linear_combination(layouter, &[(k * c, y.clone())], F::Ext::ZERO);
        }
        if let Some(c) = self.as_constant(y) {
            return self.linear_combination(layouter, &[(k * c, x.clone())], F::Ext::ZERO);
        }
        if let (Some(config), None) = (&self.mul, multiplying_constant) {
            return self.mul_in_gate(layouter, config, x, y);
        }
        let d = F::Ext::DEGREE;
        // products[i]: the coordinate i of k · e_j · e_l, with j and l.
        let mut products = vec![vec![]; d];
        for j in 0..d {
            for (l, coords) in Self::scaled_basis(k * unit::<F>(j)).iter().enumerate() {
                for (i, c) in coords.iter().enumerate().filter(|(_, c)| **c != F::ZERO) {
                    products[i].push((*c, j, l));
                }
            }
        }
        let coords = products.iter().enumerate().map(|(i, terms)| {
            let mut acc: Option<AssignedNative<F>> = None;
            for (m, j, l) in terms {
                let (c, z) = match &acc {
                    Some(acc) => (F::ONE, acc),
                    None => (F::ZERO, &x.0[*j]),
                };
                acc = Some(self.coordinate(i).add_and_mul(
                    layouter,
                    (F::ZERO, &x.0[*j]),
                    (F::ZERO, &y.0[*l]),
                    (c, z),
                    F::ZERO,
                    *m,
                )?);
            }
            acc.map_or_else(|| self.native.assign_fixed(layouter, F::ZERO), Ok)
        });
        Ok(AssignedExt(coords.collect::<Result<_, Error>>()?))
    }

    fn div(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedExt<F>,
        y: &AssignedExt<F>,
    ) -> Result<AssignedExt<F>, Error> {
        let y_inv = self.inv(layouter, y)?;
        self.mul(layouter, x, &y_inv, None)
    }

    /// Witnesses the inverse and asserts that its product with `x` is one.
    fn inv(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedExt<F>,
    ) -> Result<AssignedExt<F>, Error> {
        if let Some(c) = self.as_constant(x) {
            let inv = Option::<F::Ext>::from(c.invert())
                .ok_or(Error::Synthesis("inverting zero".into()))?;
            return self.assign_fixed(layouter, inv);
        }
        let inv = self.assign(
            layouter,
            x.value().map(|v| v.invert().unwrap_or(F::Ext::ZERO)),
        )?;
        let one = self.mul(layouter, x, &inv, None)?;
        self.assert_equal_to_fixed(layouter, &one, F::Ext::ONE)?;
        Ok(inv)
    }

    /// Witnesses `w`, the inverse of `x` or zero, and asserts `p · x = x` and
    /// `p · w = w` for `p = x · w`.
    fn inv0(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedExt<F>,
    ) -> Result<AssignedExt<F>, Error> {
        let w = self.assign(
            layouter,
            x.value().map(|v| v.invert().unwrap_or(F::Ext::ZERO)),
        )?;
        let p = self.mul(layouter, x, &w, None)?;
        let px = self.mul(layouter, &p, x, None)?;
        self.assert_equal(layouter, &px, x)?;
        let pw = self.mul(layouter, &p, &w, None)?;
        self.assert_equal(layouter, &pw, &w)?;
        Ok(w)
    }
}

/// Arithmetic over `F::Ext`, whose elements are of type `A`, mixed with the
/// native field.
pub trait ExtInstructions<F, A>: ArithInstructions<F, A>
where
    F: CircuitField + WithExtension,
    A: InnerValue<Element = F::Ext>,
{
    /// The chip operating with `native`.
    fn from_native(native: &NativeGadget<F>) -> Self;

    /// The underlying native gadget.
    fn native(&self) -> &NativeGadget<F>;

    /// The element of the base field `x`, embedded.
    fn embed(&self, layouter: &mut impl Layouter<F>, x: &AssignedNative<F>) -> Result<A, Error>;

    /// `x · c`, for `c` in the base field.
    fn scale(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &A,
        c: &AssignedNative<F>,
    ) -> Result<A, Error>;

    /// `x` if `bit` is set, `y` otherwise.
    fn select(
        &self,
        layouter: &mut impl Layouter<F>,
        bit: &AssignedBit<F>,
        x: &A,
        y: &A,
    ) -> Result<A, Error>;

    /// The product of the (non-empty) `xs`.
    fn mul_many(&self, layouter: &mut impl Layouter<F>, xs: &[A]) -> Result<A, Error>;
}

impl<F: CircuitField + WithExtension<Ext = F>> ExtInstructions<F, AssignedNative<F>>
    for NativeGadget<F>
{
    fn from_native(native: &NativeGadget<F>) -> Self {
        native.clone()
    }

    fn native(&self) -> &NativeGadget<F> {
        self
    }

    fn embed(
        &self,
        _layouter: &mut impl Layouter<F>,
        x: &AssignedNative<F>,
    ) -> Result<AssignedNative<F>, Error> {
        Ok(x.clone())
    }

    fn scale(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedNative<F>,
        c: &AssignedNative<F>,
    ) -> Result<AssignedNative<F>, Error> {
        self.mul(layouter, x, c, None)
    }

    fn select(
        &self,
        layouter: &mut impl Layouter<F>,
        bit: &AssignedBit<F>,
        x: &AssignedNative<F>,
        y: &AssignedNative<F>,
    ) -> Result<AssignedNative<F>, Error> {
        ControlFlowInstructions::select(self, layouter, bit, x, y)
    }

    fn mul_many(
        &self,
        layouter: &mut impl Layouter<F>,
        xs: &[AssignedNative<F>],
    ) -> Result<AssignedNative<F>, Error> {
        NativeGadget::mul_many(self, layouter, xs)
    }
}

impl<F: CircuitField + WithExtension> ExtInstructions<F, AssignedExt<F>> for ExtChip<F> {
    fn from_native(native: &NativeGadget<F>) -> Self {
        ExtChip::new(native)
    }

    fn native(&self) -> &NativeGadget<F> {
        &self.native
    }

    fn embed(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedNative<F>,
    ) -> Result<AssignedExt<F>, Error> {
        ExtChip::embed(self, layouter, x)
    }

    fn scale(
        &self,
        layouter: &mut impl Layouter<F>,
        x: &AssignedExt<F>,
        c: &AssignedNative<F>,
    ) -> Result<AssignedExt<F>, Error> {
        let coords =
            x.0.iter()
                .enumerate()
                .map(|(i, x_i)| self.coordinate(i).mul(layouter, x_i, c, None));
        Ok(AssignedExt(coords.collect::<Result<_, _>>()?))
    }

    fn select(
        &self,
        layouter: &mut impl Layouter<F>,
        bit: &AssignedBit<F>,
        x: &AssignedExt<F>,
        y: &AssignedExt<F>,
    ) -> Result<AssignedExt<F>, Error> {
        let coords = (x.0.iter().zip(&y.0).enumerate())
            .map(|(i, (a, b))| self.coordinate(i).select(layouter, bit, a, b));
        Ok(AssignedExt(coords.collect::<Result<_, _>>()?))
    }

    fn mul_many(
        &self,
        layouter: &mut impl Layouter<F>,
        xs: &[AssignedExt<F>],
    ) -> Result<AssignedExt<F>, Error> {
        let (first, rest) = xs.split_first().expect("a non-empty product");
        rest.iter().try_fold(first.clone(), |acc, x| self.mul(layouter, &acc, x, None))
    }
}

#[cfg(any(test, feature = "testing"))]
impl<F: CircuitField + WithExtension> crate::testing_utils::FromScratch<F> for ExtChip<F> {
    type Config = (
        <NativeGadget<F> as crate::testing_utils::FromScratch<F>>::Config,
        ExtMulConfig,
    );

    fn new_from_scratch(config: &Self::Config) -> Self {
        ExtChip::with_mul(&NativeGadget::new_from_scratch(&config.0), &config.1)
    }

    fn configure_from_scratch(
        meta: &mut midnight_proofs::plonk::ConstraintSystem<F>,
        advice_columns: &mut Vec<midnight_proofs::plonk::Column<midnight_proofs::plonk::Advice>>,
        fixed_columns: &mut Vec<midnight_proofs::plonk::Column<midnight_proofs::plonk::Fixed>>,
        instance_columns: &[midnight_proofs::plonk::Column<midnight_proofs::plonk::Instance>; 2],
    ) -> Self::Config {
        let native = NativeGadget::configure_from_scratch(
            meta,
            advice_columns,
            fixed_columns,
            instance_columns,
        );
        let columns: Vec<_> = (0..3 * F::Ext::DEGREE).map(|_| meta.advice_column()).collect();
        columns.iter().for_each(|c| meta.enable_equality(*c));
        (native, ExtMulConfig::configure(meta, &columns))
    }

    fn load_from_scratch(&self, layouter: &mut impl Layouter<F>) -> Result<(), Error> {
        self.native.load_from_scratch(layouter)
    }
}

#[cfg(all(test, feature = "dev-curves"))]
mod tests {
    use midnight_curves::goldilocks::{Goldilocks as F, GoldilocksExt2 as E};
    use midnight_proofs::{
        circuit::SimpleFloorPlanner,
        dev::MockProver,
        plonk::{Circuit, ConstraintSystem},
    };
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    use super::*;
    use crate::{instructions::arithmetic, testing_utils::FromScratch};

    macro_rules! test {
        ($op:ident) => {
            #[test]
            fn $op() {
                arithmetic::tests::$op::<F, AssignedExt<F>, ExtChip<F>>("ext_chip");
            }
        };
    }

    test!(test_add);
    test!(test_sub);
    test!(test_mul);
    test!(test_neg);
    test!(test_pow);
    test!(test_linear_combination);
    test!(test_add_and_mul);

    /// Checks products, quotients, inverses and linear combinations of random
    /// elements against their expected values, shifted by `offset`.
    #[derive(Clone)]
    struct RandomCircuit {
        x: E,
        y: E,
        offset: E,
    }

    impl Circuit<F> for RandomCircuit {
        type Config = <ExtChip<F> as FromScratch<F>>::Config;
        type FloorPlanner = SimpleFloorPlanner;
        type Params = ();

        fn without_witnesses(&self) -> Self {
            self.clone()
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
            let instance_columns = [meta.instance_column(), meta.instance_column()];
            ExtChip::configure_from_scratch(meta, &mut vec![], &mut vec![], &instance_columns)
        }

        fn synthesize(
            &self,
            config: Self::Config,
            mut layouter: impl Layouter<F>,
        ) -> Result<(), Error> {
            let chip = ExtChip::<F>::new_from_scratch(&config);
            let l = &mut layouter;
            let (x, y) = (self.x, self.y);
            let ax = chip.assign(l, Value::known(x))?;
            let ay = chip.assign(l, Value::known(y))?;
            let zero = chip.assign(l, Value::known(E::ZERO))?;
            let k = E::from(5) + y;
            let checks = [
                (chip.mul(l, &ax, &ay, None)?, x * y),
                (chip.mul(l, &ax, &ay, Some(k))?, k * x * y),
                (chip.div(l, &ax, &ay)?, x * y.invert().unwrap()),
                (chip.inv(l, &ax)?, x.invert().unwrap()),
                (chip.inv0(l, &ax)?, x.invert().unwrap()),
                (chip.inv0(l, &zero)?, E::ZERO),
                (
                    chip.linear_combination(l, &[(k, ax.clone()), (x, ay.clone())], y)?,
                    k * x + x * y + y,
                ),
            ];
            for (assigned, expected) in checks {
                chip.assert_equal_to_fixed(l, &assigned, expected + self.offset)?;
            }
            chip.load_from_scratch(l)
        }
    }

    #[test]
    fn test_random() {
        let mut rng = ChaCha8Rng::seed_from_u64(0xc0ffee);
        let (x, y) = (E::random(&mut rng), E::random(&mut rng));
        let run = |offset| {
            let circuit = RandomCircuit { x, y, offset };
            MockProver::run(&circuit, vec![vec![], vec![]]).unwrap().verify().is_ok()
        };
        assert!(run(E::ZERO));
        assert!(!run(E::ONE));
    }
}
