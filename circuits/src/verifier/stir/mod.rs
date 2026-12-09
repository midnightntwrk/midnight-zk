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

//! In-circuit verification of [`StirPCS`] openings over Goldilocks, with the
//! Poseidon transcript and Merkle hash of
//! [`PoseidonGoldilocks`](midnight_proofs::transcript::PoseidonGoldilocks).
//!
//! Every check that a proof may fail is not asserted, but recorded in a
//! [`StirGuard`] as a value that must be zero, so that the checks of a proof
//! can be discarded.
//!
//! Unlike the off-circuit verifier, the circuit checks every sampled position,
//! repeated or not. The quotient by the points of the opened leaves excludes
//! the repeated ones through a bit per position, constrained to be set iff its
//! leaf is that of a previous position.

mod transcript;

use std::collections::BTreeMap;

use ff::{Field, PrimeField};
use midnight_curves::goldilocks::{Goldilocks as F, GoldilocksExt2 as E};
use midnight_proofs::{
    circuit::{Layouter, Value},
    plonk::Error,
    poly::{
        PolynomialLabel,
        fri::{
            FriCommitment,
            merkle::{Digest, MerkleHash, digest_elements, elements_digest, expand_multi_path},
        },
        stir::StirPCS,
    },
    transcript::{Hashable, PoseidonGoldilocks as P},
};
pub use transcript::PoseidonGoldilocksTranscriptGadget;

use crate::{
    field::{AssignedExt, AssignedNative, ExtChip, ExtInstructions, NativeGadget},
    hash::poseidon_goldilocks::{AssignedDigest, PoseidonGoldilocksChip},
    instructions::{
        ArithInstructions, AssertionInstructions, AssignmentInstructions, ControlFlowInstructions,
        DecompositionInstructions,
    },
    types::{AssignedBit, InnerValue, Instantiable},
    verifier::{
        ScalarChip,
        pcs::{InCircuitPCS, VerifierQuery},
        transcript_gadget::{InCircuitHashable, InCircuitTranscript},
    },
};

/// The value of `v`, if known.
fn known<T>(v: Value<T>) -> Option<T> {
    let mut known = None;
    v.map(|v| known = Some(v));
    known
}

/// `i` with its `bits` lowest bits reversed.
fn bit_reverse(i: usize, bits: u32) -> usize {
    match bits {
        0 => 0,
        _ => i.reverse_bits() >> (usize::BITS - bits),
    }
}

/// The generator of the subgroup of order `2^log_n`.
fn root_of_unity(log_n: u32) -> F {
    F::ROOT_OF_UNITY.pow_vartime([1u64 << (F::S - log_n)])
}

/// The point at position `pos` of the subgroup of order `2^log_n`, in
/// bit-reversed order.
fn subgroup_point(log_n: u32, pos: usize) -> F {
    root_of_unity(log_n).pow_vartime([bit_reverse(pos, log_n) as u64])
}

/// The checks of an opening proof, as values that must be zero.
#[derive(Clone, Debug, Default)]
pub struct StirGuard {
    zeros: Vec<AssignedNative<F>>,
}

impl StirGuard {
    /// The values that must be zero.
    pub fn zeros(&self) -> &[AssignedNative<F>] {
        &self.zeros
    }

    /// Asserts that the checks pass.
    pub fn assert(
        &self,
        layouter: &mut impl Layouter<F>,
        native: &NativeGadget<F>,
    ) -> Result<(), Error> {
        (self.zeros.iter()).try_for_each(|z| native.assert_equal_to_fixed(layouter, z, F::ZERO))
    }

    fn push_ext(&mut self, x: &AssignedExt<F>) {
        self.zeros.extend(x.0.iter().cloned());
    }
}

/// An in-circuit commitment of [`StirPCS`]: its root and the labels of its
/// polynomials.
#[derive(Clone, Debug)]
pub struct StirCommitment {
    root: AssignedDigest,
    labels: Vec<PolynomialLabel>,
}

impl InnerValue for StirCommitment {
    type Element = FriCommitment;

    fn value(&self) -> Value<FriCommitment> {
        let root = Value::<Vec<F>>::from_iter(self.root.iter().map(|x| x.value().copied()));
        root.map(|root| FriCommitment::new(elements_digest(&root), self.labels.clone()))
    }
}

impl Instantiable<F> for StirCommitment {
    fn as_public_input(commitment: &FriCommitment) -> Vec<F> {
        digest_elements(commitment.root()).to_vec()
    }

    #[cfg(any(test, feature = "testing"))]
    fn from_public_input(fields: &[F]) -> Option<FriCommitment> {
        Some(FriCommitment::new(elements_digest(fields), vec![]))
    }
}

impl InCircuitHashable<F> for StirCommitment {
    type Chip = StirChips;
    type Shape = [PolynomialLabel];

    fn assign_read(
        layouter: &mut impl Layouter<F>,
        chips: &StirChips,
        labels: &[PolynomialLabel],
        value: Option<FriCommitment>,
    ) -> Result<Self, Error> {
        let root = digest_elements(value.as_ref().map_or(&Digest::default(), |c| c.root()));
        let root = chips.native.assign_many(layouter, &root.map(Value::known))?;
        Ok(StirCommitment {
            root: root.try_into().unwrap(),
            labels: labels.to_vec(),
        })
    }

    fn to_input(
        &self,
        _layouter: &mut impl Layouter<F>,
        _chips: &StirChips,
    ) -> Result<Vec<AssignedNative<F>>, Error> {
        Ok(self.root.to_vec())
    }
}

/// An in-circuit query: `commitment`'s polynomial `label` at `point` is
/// `eval`.
#[derive(Clone, Debug)]
struct StirQuery<'a> {
    point: AssignedExt<F>,
    commitment: &'a StirCommitment,
    label: PolynomialLabel,
    eval: AssignedExt<F>,
}

/// The chips of the [STIR verifier](self), for polynomials of `2^k`
/// coefficients.
#[derive(Clone, Debug)]
pub struct StirChips {
    native: NativeGadget<F>,
    ext: ExtChip<F>,
    poseidon: PoseidonGoldilocksChip,
    k: u32,
}

impl StirChips {
    /// The chips operating with `native` and `poseidon`, for polynomials of
    /// `2^k` coefficients.
    pub fn new(native: &NativeGadget<F>, poseidon: &PoseidonGoldilocksChip, k: u32) -> Self {
        StirChips {
            native: native.clone(),
            ext: ExtChip::new(native),
            poseidon: poseidon.clone(),
            k,
        }
    }

    /// The native gadget.
    pub fn native(&self) -> &NativeGadget<F> {
        &self.native
    }

    /// The extension chip.
    pub fn ext(&self) -> &ExtChip<F> {
        &self.ext
    }

    /// The inverse of `x`, witnessed, recording that its product with `x` is
    /// one.
    fn inv_base(
        &self,
        l: &mut impl Layouter<F>,
        x: &AssignedNative<F>,
        guard: &mut StirGuard,
    ) -> Result<AssignedNative<F>, Error> {
        let inv = self.native.assign(l, x.value().map(|v| v.invert().unwrap_or(F::ZERO)))?;
        let one = self.native.add_and_mul(
            l,
            (F::ZERO, x),
            (F::ZERO, &inv),
            (F::ZERO, x),
            -F::ONE,
            F::ONE,
        )?;
        guard.zeros.push(one);
        Ok(inv)
    }

    /// As [`Self::inv_base`], over the extension.
    fn inv_ext(
        &self,
        l: &mut impl Layouter<F>,
        x: &AssignedExt<F>,
        guard: &mut StirGuard,
    ) -> Result<AssignedExt<F>, Error> {
        let inv = self.ext.assign(l, x.value().map(|v| v.invert().unwrap_or(E::ZERO)))?;
        let one = self.ext.mul(l, x, &inv, None)?;
        guard.push_ext(&self.ext.add_constant(l, &one, -E::ONE)?);
        Ok(inv)
    }

    /// The `n` lowest bits of the canonical representation of `x`.
    fn low_bits(
        &self,
        l: &mut impl Layouter<F>,
        x: &AssignedNative<F>,
        n: u32,
    ) -> Result<Vec<AssignedBit<F>>, Error> {
        let mut bits = self.native.assigned_to_le_bits(l, x, Some(F::NUM_BITS as usize), true)?;
        bits.truncate(n as usize);
        Ok(bits)
    }

    /// `start · Π_t bases[t]^bits[t]`.
    fn pow_bits(
        &self,
        l: &mut impl Layouter<F>,
        start: &AssignedNative<F>,
        bits: &[AssignedBit<F>],
        bases: &[F],
    ) -> Result<AssignedNative<F>, Error> {
        let mut acc = start.clone();
        for (bit, base) in bits.iter().zip(bases) {
            let b: AssignedNative<F> = bit.clone().into();
            acc = self.native.add_and_mul(
                l,
                (F::ONE, &acc),
                (F::ZERO, &b),
                (F::ZERO, &acc),
                F::ZERO,
                *base - F::ONE,
            )?;
        }
        Ok(acc)
    }

    /// The root of the tree in which `leaf` has the path `siblings`, at the
    /// index of little-endian `bits`.
    fn merkle_root(
        &self,
        l: &mut impl Layouter<F>,
        mut node: AssignedDigest,
        bits: &[AssignedBit<F>],
        siblings: &[AssignedDigest],
    ) -> Result<AssignedDigest, Error> {
        for (bit, sibling) in bits.iter().zip(siblings) {
            let mut left = node.clone();
            let mut right = sibling.clone();
            for i in 0..4 {
                (left[i], right[i]) = self.native.cond_swap(l, bit, &node[i], &sibling[i])?;
            }
            node = self.poseidon.hash_node(l, &self.native, &left, &right)?;
        }
        Ok(node)
    }

    /// Records that `root` is the root of the tree in which the leaf of
    /// `values` has the path `siblings` at the index of `bits`.
    fn check_path(
        &self,
        l: &mut impl Layouter<F>,
        values: &[AssignedNative<F>],
        bits: &[AssignedBit<F>],
        siblings: &[AssignedDigest],
        root: &AssignedDigest,
        guard: &mut StirGuard,
    ) -> Result<(), Error> {
        let leaf = self.poseidon.hash_leaf(l, &self.native, values)?;
        let computed = self.merkle_root(l, leaf, bits, siblings)?;
        for (a, b) in computed.iter().zip(root) {
            guard.zeros.push(self.native.sub(l, a, b)?);
        }
        Ok(())
    }

    /// Assigns the digests of `path`, or `depth` default digests.
    fn assign_path(
        &self,
        l: &mut impl Layouter<F>,
        path: Option<&Vec<Digest>>,
        depth: usize,
    ) -> Result<Vec<AssignedDigest>, Error> {
        (0..depth)
            .map(|d| {
                let digest = path.and_then(|p| p.get(d).copied()).unwrap_or_default();
                let elements = digest_elements(&digest);
                let assigned = self.native.assign_many(l, &elements.map(Value::known))?;
                Ok(assigned.try_into().unwrap())
            })
            .collect()
    }

    /// The polynomial of coefficients `coeffs` at `x`.
    fn eval_coeffs(
        &self,
        l: &mut impl Layouter<F>,
        coeffs: &[AssignedExt<F>],
        x: &AssignedNative<F>,
    ) -> Result<AssignedExt<F>, Error> {
        let native = &self.native;
        let coords = (0..2).map(|i| {
            let (top, rest) = coeffs.split_last().expect("a polynomial has coefficients");
            let mut acc = top.0[i].clone();
            for c in rest.iter().rev() {
                acc = native.add_and_mul(
                    l,
                    (F::ZERO, &acc),
                    (F::ZERO, x),
                    (F::ONE, &c.0[i]),
                    F::ZERO,
                    F::ONE,
                )?;
            }
            Ok(acc)
        });
        Ok(AssignedExt(coords.collect::<Result<_, Error>>()?))
    }

    fn assign_exts(
        &self,
        l: &mut impl Layouter<F>,
        values: &[E],
    ) -> Result<Vec<AssignedExt<F>>, Error> {
        values.iter().map(|v| self.ext.assign(l, Value::known(*v))).collect()
    }
}

/// A point, and the queries at it with their power of `α`.
type PointQueries = (AssignedExt<F>, Vec<(usize, AssignedExt<F>)>);

/// The in-circuit view of the DEEP quotient of the queries, as in the
/// off-circuit verifier.
struct Deep<'a> {
    groups: Vec<&'a StirCommitment>,
    positions: Vec<(usize, usize)>,
    /// The distinct points, and, at every point, the queries and their power
    /// of `α`.
    points: Vec<PointQueries>,
    /// `Σ α^j f_j(z)` over the queries at every point `z`.
    evals: Vec<AssignedExt<F>>,
}

impl<'a> Deep<'a> {
    fn new(
        l: &mut impl Layouter<F>,
        chips: &StirChips,
        queries: &[StirQuery<'a>],
        alpha: &AssignedExt<F>,
    ) -> Result<Self, Error> {
        let mut by_labels = BTreeMap::new();
        for q in queries {
            by_labels.entry(q.commitment.labels.clone()).or_insert(q.commitment);
        }
        let positions = (queries.iter())
            .map(|q| {
                let group = by_labels.keys().position(|labels| *labels == q.commitment.labels);
                let column = q.commitment.labels.iter().position(|x| *x == q.label);
                group
                    .zip(column)
                    .ok_or(Error::Synthesis("a query label is not committed".into()))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut points: Vec<PointQueries> = vec![];
        let mut alpha_j = chips.ext.assign_fixed(l, E::ONE)?;
        let mut evals: Vec<AssignedExt<F>> = vec![];
        for (j, q) in queries.iter().enumerate() {
            let i = match points.iter().position(|(z, _)| z.0 == q.point.0) {
                Some(i) => i,
                None => {
                    points.push((q.point.clone(), vec![]));
                    evals.push(chips.ext.assign_fixed(l, E::ZERO)?);
                    points.len() - 1
                }
            };
            let term = chips.ext.mul(l, &alpha_j, &q.eval, None)?;
            evals[i] = chips.ext.add(l, &evals[i], &term)?;
            points[i].1.push((j, alpha_j.clone()));
            alpha_j = chips.ext.mul(l, &alpha_j, alpha, None)?;
        }
        Ok(Deep {
            groups: by_labels.into_values().collect(),
            positions,
            points,
            evals,
        })
    }

    /// The quotient at `x`, where `rows[group][column]` is the committed
    /// polynomial `column` of `group` at `x`.
    fn eval(
        &self,
        l: &mut impl Layouter<F>,
        chips: &StirChips,
        x: &AssignedNative<F>,
        rows: &[Vec<AssignedNative<F>>],
        guard: &mut StirGuard,
    ) -> Result<AssignedExt<F>, Error> {
        let mut sum: Option<AssignedExt<F>> = None;
        for ((z, at_z), eval) in self.points.iter().zip(&self.evals) {
            // `Σ α^j f_j(x)` over the queries at `z`, coordinate by coordinate.
            let numerator = (0..2)
                .map(|i| {
                    let terms: Vec<_> = (at_z.iter())
                        .map(|(j, alpha_j)| {
                            let (g, c) = self.positions[*j];
                            (alpha_j.0[i].clone(), rows[g][c].clone())
                        })
                        .collect();
                    let mut acc = chips.native.neg(l, &eval.0[i])?;
                    for (a, f) in terms {
                        acc = chips.native.add_and_mul(
                            l,
                            (F::ZERO, &a),
                            (F::ZERO, &f),
                            (F::ONE, &acc),
                            F::ZERO,
                            F::ONE,
                        )?;
                    }
                    Ok(acc)
                })
                .collect::<Result<Vec<_>, Error>>()?;
            let x_ext = chips.ext.embed(l, x)?;
            let denominator = chips.ext.sub(l, &x_ext, z)?;
            let inv = chips.inv_ext(l, &denominator, guard)?;
            let term = chips.ext.mul(l, &AssignedExt(numerator), &inv, None)?;
            sum = Some(match sum {
                Some(s) => chips.ext.add(l, &s, &term)?,
                None => term,
            });
        }
        Ok(sum.expect("there is a query"))
    }
}

/// The verifier's view of \`f_{i+1}\`, from the values of \`g_i\` at the
/// out-of-domain point and at the points of the opened leaves, of which the
/// repeated ones are excluded: \`f_{i+1}(x) = (g_i(x) - Ans(x)) / D(x)\` times
/// the degree correction, where \`D = (X - r_out) V\`, \`V\` vanishes at the
/// points, and \`Ans\` interpolates the values.
struct Quotient {
    /// The coefficients of \`Ans\` and of \`D\`.
    ans: Vec<AssignedExt<F>>,
    den: Vec<AssignedExt<F>>,
    r: AssignedExt<F>,
    /// The bits of the number of points plus one, and \`r\` to that power.
    exponent_bits: Vec<AssignedBit<F>>,
    r_power: AssignedExt<F>,
}

impl Quotient {
    #[allow(clippy::too_many_arguments)]
    fn new(
        l: &mut impl Layouter<F>,
        chips: &StirChips,
        r_out: AssignedExt<F>,
        value: &AssignedExt<F>,
        points: Vec<AssignedNative<F>>,
        leaves: &[Option<usize>],
        folds: &[AssignedExt<F>],
        r: AssignedExt<F>,
        guard: &mut StirGuard,
    ) -> Result<Self, Error> {
        let (native, ext) = (&chips.native, &chips.ext);
        let one: AssignedNative<F> = native.assign_fixed(l, F::ONE)?;
        let ext_one = ext.assign_fixed(l, E::ONE)?;

        // The repeated points, and the constraints on their bits.
        let mut repeated = vec![];
        for (j, a) in points.iter().enumerate() {
            let is_repeated = leaves[j].is_some_and(|leaf| leaves[..j].contains(&Some(leaf)));
            let bit: AssignedBit<F> = native.assign(l, Value::known(is_repeated))?;
            let mut product = one.clone();
            for b in &points[..j] {
                let diff = native.sub(l, a, b)?;
                product = native.mul(l, &product, &diff, None)?;
            }
            let b: AssignedNative<F> = bit.clone().into();
            guard.zeros.push(native.mul(l, &b, &product, None)?);
            let inv = native.assign(l, product.value().map(|v| v.invert().unwrap_or(F::ZERO)))?;
            let check = native.add_and_mul(
                l,
                (F::ZERO, &product),
                (F::ZERO, &inv),
                (F::ZERO, &b),
                -F::ONE,
                F::ONE,
            )?;
            let not_b = native.linear_combination(l, &[(-F::ONE, b.clone())], F::ONE)?;
            guard.zeros.push(native.mul(l, &not_b, &check, None)?);
            repeated.push(bit);
        }

        let kept = (repeated.iter())
            .map(|b| native.linear_combination(l, &[(-F::ONE, b.clone().into())], F::ONE))
            .collect::<Result<Vec<_>, Error>>()?;

        // The weights of the points.
        let mut weights = vec![];
        for (j, a) in points.iter().enumerate() {
            let mut product = one.clone();
            for (k, b) in points.iter().enumerate().filter(|(k, _)| *k != j) {
                let diff = native.sub(l, a, b)?;
                let factor = native.select(l, &repeated[k], &one, &diff)?;
                product = native.mul(l, &product, &factor, None)?;
            }
            let product = native.select(l, &repeated[j], &one, &product)?;
            let a_ext = ext.embed(l, a)?;
            let diff_out = ext.sub(l, &a_ext, &r_out)?;
            let denominator = chips.ext.scale(l, &diff_out, &product)?;
            let inv = chips.inv_ext(l, &denominator, guard)?;
            let weight = ext.mul(l, &folds[j], &inv, None)?;
            weights.push(chips.ext.scale(l, &weight, &kept[j])?);
        }
        let mut product_out = ext_one.clone();
        for (b, rep) in points.iter().zip(&repeated) {
            let b_ext = ext.embed(l, b)?;
            let diff = ext.sub(l, &r_out, &b_ext)?;
            let factor = chips.ext.select(l, rep, &ext_one, &diff)?;
            product_out = ext.mul(l, &product_out, &factor, None)?;
        }
        let inv_out = chips.inv_ext(l, &product_out, guard)?;
        let weight_out = ext.mul(l, value, &inv_out, None)?;

        // The number of points plus one, `2 + Σ (1 - repeated)`.
        let terms: Vec<_> = repeated.iter().map(|b| (-F::ONE, b.clone().into())).collect();
        let exponent = native.linear_combination(l, &terms, F::from(points.len() as u64 + 2))?;
        let num_bits = (points.len() as u32 + 3).next_power_of_two().trailing_zeros() + 1;
        let exponent_bits = chips.low_bits(l, &exponent, num_bits)?;
        let mut r_power = ext_one.clone();
        for bit in exponent_bits.iter().rev() {
            r_power = ext.mul(l, &r_power, &r_power, None)?;
            let multiplied = ext.mul(l, &r_power, &r, None)?;
            r_power = chips.ext.select(l, bit, &multiplied, &r_power)?;
        }

        // The coefficients of `V`, the product of `X - a` over the kept points.
        let mut v = vec![one.clone()];
        for (a, kept) in points.iter().zip(&kept) {
            // `X - a` if kept, `1` otherwise, is `kept · X + t`.
            let t = native.add_and_mul(
                l,
                (-F::ONE, kept),
                (F::ZERO, a),
                (F::ZERO, a),
                F::ONE,
                -F::ONE,
            )?;
            let mut next = vec![native.mul(l, &t, &v[0], None)?];
            for m in 1..v.len() {
                let high = native.mul(l, kept, &v[m - 1], None)?;
                next.push(native.add_and_mul(
                    l,
                    (F::ZERO, &t),
                    (F::ZERO, &v[m]),
                    (F::ONE, &high),
                    F::ZERO,
                    F::ONE,
                )?);
            }
            next.push(native.mul(l, kept, &v[v.len() - 1], None)?);
            v = next;
        }

        // `B = Σ w_j V / (X - a_j)`, by synthetic division, where `w_j` is zero
        // at the repeated points.
        let zero: AssignedNative<F> = native.assign_fixed(l, F::ZERO)?;
        let mut b = vec![vec![zero.clone(), zero]; v.len() - 1];
        for (a, w) in points.iter().zip(&weights) {
            let mut q = v[v.len() - 1].clone();
            for m in (0..v.len() - 1).rev() {
                for (i, b_i) in b[m].iter_mut().enumerate() {
                    *b_i = native.add_and_mul(
                        l,
                        (F::ZERO, &w.0[i]),
                        (F::ZERO, &q),
                        (F::ONE, b_i),
                        F::ZERO,
                        F::ONE,
                    )?;
                }
                if m > 0 {
                    q = native.add_and_mul(
                        l,
                        (F::ZERO, a),
                        (F::ZERO, &q),
                        (F::ONE, &v[m]),
                        F::ZERO,
                        F::ONE,
                    )?;
                }
            }
        }
        let b: Vec<_> = b.into_iter().map(AssignedExt).collect();

        // `Ans = B (X - r_out) + weight_out V` and `D = (X - r_out) V`.
        let neg_r_out = ext.linear_combination(l, &[(-E::ONE, r_out)], E::ZERO)?;
        let (mut ans, mut den) = (vec![], vec![]);
        for m in 0..v.len() {
            let mut terms = vec![(E::ONE, chips.ext.scale(l, &weight_out, &v[m])?)];
            let mut den_terms = vec![(E::ONE, chips.ext.scale(l, &neg_r_out, &v[m])?)];
            if m > 0 {
                terms.push((E::ONE, b[m - 1].clone()));
                den_terms.push((E::ONE, ext.embed(l, &v[m - 1])?));
            }
            if m < b.len() {
                terms.push((E::ONE, ext.mul(l, &neg_r_out, &b[m], None)?));
            }
            ans.push(ext.linear_combination(l, &terms, E::ZERO)?);
            den.push(ext.linear_combination(l, &den_terms, E::ZERO)?);
        }
        den.push(ext.embed(l, &v[v.len() - 1])?);

        Ok(Quotient {
            ans,
            den,
            r,
            exponent_bits,
            r_power,
        })
    }

    /// The polynomial of coefficients \`coeffs\` at the points \`first · c_s\`,
    /// for the constants \`consts\` of order dividing their number \`K\`: from
    /// \`P(X) = Σ_r X^r P_r(X^K)\`, it is \`Σ_r c_s^r first^r P_r(first^K)\`,
    /// where \`powers\` are \`first^r\` for \`r ≤ K\`.
    fn eval_on_coset(
        l: &mut impl Layouter<F>,
        chips: &StirChips,
        coeffs: &[AssignedExt<F>],
        powers: &[AssignedNative<F>],
        consts: &[F],
    ) -> Result<Vec<AssignedExt<F>>, Error> {
        let arity = consts.len();
        let parts = (0..arity.min(coeffs.len()))
            .map(|r| {
                let chunk: Vec<_> = coeffs.iter().skip(r).step_by(arity).cloned().collect();
                let part = chips.eval_coeffs(l, &chunk, &powers[arity])?;
                match r {
                    0 => Ok(part),
                    _ => chips.ext.scale(l, &part, &powers[r]),
                }
            })
            .collect::<Result<Vec<_>, Error>>()?;
        (consts.iter())
            .map(|c| {
                let terms: Vec<_> = (parts.iter().enumerate())
                    .map(|(r, p)| (E::from(c.pow_vartime([r as u64])), p.clone()))
                    .collect();
                chips.ext.linear_combination(l, &terms, E::ZERO)
            })
            .collect()
    }

    /// \`f_{i+1}\` at the points of a leaf of the domain of size \`2^log_n\`,
    /// whose first point is \`first\`, for the values \`values\` of \`g_i\`
    /// there.
    fn eval_leaf(
        &self,
        l: &mut impl Layouter<F>,
        chips: &StirChips,
        first: &AssignedNative<F>,
        log_n: u32,
        values: &[AssignedExt<F>],
        guard: &mut StirGuard,
    ) -> Result<Vec<AssignedExt<F>>, Error> {
        let (native, ext) = (&chips.native, &chips.ext);
        let consts: Vec<F> = (0..values.len()).map(|s| subgroup_point(log_n, s)).collect();
        let mut powers = vec![native.assign_fixed(l, F::ONE)?];
        for _ in 0..values.len() {
            powers.push(native.mul(l, powers.last().unwrap(), first, None)?);
        }
        let ans = Self::eval_on_coset(l, chips, &self.ans, &powers, &consts)?;
        let den = Self::eval_on_coset(l, chips, &self.den, &powers, &consts)?;

        // `first^(e + 1)`, then `x^(e + 1)` at every point `x = first · c`.
        let mut first_power = powers[0].clone();
        for bit in self.exponent_bits.iter().rev() {
            first_power = native.mul(l, &first_power, &first_power, None)?;
            let multiplied = native.mul(l, &first_power, first, None)?;
            first_power = native.select(l, bit, &multiplied, &first_power)?;
        }
        (values.iter().enumerate())
            .map(|(s, value)| {
                let x = native.mul_by_constant(l, first, consts[s])?;
                let bases: Vec<F> = (0..self.exponent_bits.len())
                    .map(|t| consts[s].pow_vartime([1u64 << t]))
                    .collect();
                let x_power = chips.pow_bits(l, &first_power, &self.exponent_bits, &bases)?;

                // `(g_i(x) - Ans(x)) / D(x)` times `(1 - (r x)^(e + 1)) / (1 - r x)`.
                let rx_power = chips.ext.scale(l, &self.r_power, &x_power)?;
                let numerator = ext.linear_combination(l, &[(-E::ONE, rx_power)], E::ONE)?;
                let rx = chips.ext.scale(l, &self.r, &x)?;
                let one_minus_rx = ext.linear_combination(l, &[(-E::ONE, rx)], E::ONE)?;
                let denominator = ext.mul(l, &den[s], &one_minus_rx, None)?;
                let inv = chips.inv_ext(l, &denominator, guard)?;
                let diff = ext.sub(l, value, &ans[s])?;
                let numerator = ext.mul(l, &diff, &numerator, None)?;
                ext.mul(l, &numerator, &inv, None)
            })
            .collect()
    }
}

/// The opening of a leaf at a sampled position: the position's bits, and the
/// leaf's values and path, as parsed off-circuit.
struct Opened<T> {
    values: Vec<T>,
    path: Option<Vec<Digest>>,
}

/// Parses the openings of the leaves of `positions` (if known) and their
/// multi-path, as written by the prover, and returns those of every position.
/// `read_leaf` reads the values of a leaf.
fn parse_openings<V: Clone, T: InCircuitTranscript<F>>(
    positions: &Option<Vec<usize>>,
    depth: u32,
    transcript: &mut T,
    mut read_leaf: impl FnMut(&mut T, usize) -> Vec<V>,
    hash: impl Fn(&[V]) -> Digest,
) -> Vec<Opened<V>>
where
    FriCommitment: Hashable<T::Hash>,
{
    let Some(positions) = positions else {
        return vec![];
    };
    let mut distinct = positions.clone();
    distinct.sort_unstable();
    distinct.dedup();
    let values: Vec<Vec<V>> = distinct.iter().map(|p| read_leaf(transcript, *p)).collect();
    let leaves: Vec<_> = distinct.iter().zip(&values).map(|(p, v)| (*p, hash(v))).collect();
    let read_digest = || transcript.read_unabsorbed::<FriCommitment>().map(|c| *c.root());
    let paths = expand_multi_path::<F, P>(depth, &leaves, read_digest).map(|(_, paths)| paths);
    (positions.iter())
        .map(|p| {
            let i = distinct.binary_search(p).unwrap();
            Opened {
                values: values[i].clone(),
                path: paths.as_ref().map(|paths| paths[i].clone()),
            }
        })
        .collect()
}

/// In-circuit verification of [`StirPCS`] openings, whose commitments are
/// hashed with Poseidon.
impl<const LOG_BLOWUP: u32, const LOG_FOLDING: u32, const POW_BITS: u32> InCircuitPCS<F>
    for StirPCS<LOG_BLOWUP, LOG_FOLDING, POW_BITS, P>
{
    type CommitmentChip = StirChips;
    type AssignedCommitment = StirCommitment;
    type AssignedVerificationGuard = StirGuard;

    const PUBLIC_FIXED_COMMITMENT: bool = true;

    fn fixed_commitment(_labels: &[PolynomialLabel]) -> StirCommitment {
        unimplemented!("the fixed commitment of STIR is a Merkle root, assigned as a public input")
    }

    fn fixed_base_labels(_labels: &[PolynomialLabel]) -> Vec<PolynomialLabel> {
        unimplemented!("STIR commitments are not made of curve points")
    }

    fn assign_commitment(
        layouter: &mut impl Layouter<F>,
        chips: &StirChips,
        value: Value<FriCommitment>,
        labels: &[PolynomialLabel],
    ) -> Result<StirCommitment, Error> {
        PolynomialLabel::assert_distinct(labels);
        let root = value.map(|c| digest_elements(c.root())).transpose_array();
        let root = chips.native.assign_many(layouter, &root)?;
        Ok(StirCommitment {
            root: root.try_into().unwrap(),
            labels: labels.to_vec(),
        })
    }

    fn read_commitment<T>(
        layouter: &mut impl Layouter<F>,
        chips: &StirChips,
        transcript: &mut T,
        labels: &[PolynomialLabel],
    ) -> Result<StirCommitment, Error>
    where
        FriCommitment: Hashable<T::Hash>,
        T: InCircuitTranscript<F>,
    {
        // An empty group is never written to the transcript.
        if labels.is_empty() {
            return StirCommitment::assign_read(layouter, chips, labels, None);
        }
        transcript.read(layouter, chips, labels)
    }

    fn commitment_labels(commitment: &StirCommitment) -> Vec<PolynomialLabel> {
        commitment.labels.clone()
    }

    fn multi_prepare<T>(
        layouter: &mut impl Layouter<F>,
        chips: &StirChips,
        _scalar_chip: &ScalarChip<F>,
        queries: &[VerifierQuery<'_, F, Self>],
        transcript: &mut T,
    ) -> Result<StirGuard, Error>
    where
        F: Hashable<T::Hash>,
        E: Hashable<T::Hash>,
        FriCommitment: Hashable<T::Hash>,
        T: InCircuitTranscript<F>,
    {
        let queries: Vec<_> = (queries.iter())
            .map(|q| {
                assert!(q.root_of.is_none(), "STIR does not open at roots");
                StirQuery {
                    point: q.point.clone(),
                    commitment: q.commitment,
                    label: q.label.clone(),
                    eval: q.eval.clone(),
                }
            })
            .collect();
        StirVerifierGadget::<LOG_BLOWUP, LOG_FOLDING, POW_BITS> {
            chips: chips.clone(),
        }
        .multi_prepare(layouter, &queries, transcript)
    }
}

/// The in-circuit verifier of [`StirPCS`] openings, with the same parameters.
struct StirVerifierGadget<const LOG_BLOWUP: u32, const LOG_FOLDING: u32, const POW_BITS: u32> {
    chips: StirChips,
}

impl<const LOG_BLOWUP: u32, const LOG_FOLDING: u32, const POW_BITS: u32>
    StirVerifierGadget<LOG_BLOWUP, LOG_FOLDING, POW_BITS>
{
    /// The in-circuit counterpart of the off-circuit `multi_prepare`.
    fn multi_prepare<T>(
        &self,
        l: &mut impl Layouter<F>,
        queries: &[StirQuery],
        transcript: &mut T,
    ) -> Result<StirGuard, Error>
    where
        F: Hashable<T::Hash>,
        E: Hashable<T::Hash>,
        FriCommitment: Hashable<T::Hash>,
        T: InCircuitTranscript<F>,
    {
        let k = self.chips.k;
        type S<const A: u32, const B: u32, const C: u32> = StirPCS<A, B, C, P>;
        let chips = &self.chips;
        let (native, ext) = (&chips.native, &chips.ext);
        let mut guard = StirGuard::default();
        let rounds = S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS>::num_rounds(k);
        let log_n = k + LOG_BLOWUP;
        assert!(
            log_n <= F::S && log_n >= LOG_FOLDING + rounds,
            "k is out of range"
        );
        let arity = 1usize << LOG_FOLDING;
        let generator = native.assign_fixed(l, F::MULTIPLICATIVE_GENERATOR)?;

        let alpha = transcript.squeeze_challenge::<AssignedExt<F>>(l)?;
        let deep = Deep::new(l, chips, queries, &alpha)?;
        let mut root = transcript.read::<StirCommitment>(l, chips, &[])?.root;
        let mut quotient: Option<Quotient> = None;
        let mut degree = 1usize << k;
        for i in 0..=rounds {
            let log_n = log_n - i;
            let omega = root_of_unity(log_n);
            let beta = transcript.squeeze_challenge::<AssignedExt<F>>(l)?;
            degree = (degree >> LOG_FOLDING).max(1);
            let (next, last) = if i < rounds {
                let next_root = transcript.read::<StirCommitment>(l, chips, &[])?.root;
                let r_out = transcript.squeeze_challenge::<AssignedExt<F>>(l)?;
                let value = transcript.read::<AssignedExt<F>>(l, ext, &())?;
                (Some((next_root, r_out, value)), vec![])
            } else {
                let last = (0..degree)
                    .map(|_| transcript.read::<AssignedExt<F>>(l, ext, &()))
                    .collect::<Result<_, _>>()?;
                (None, last)
            };
            if POW_BITS > 0 {
                let seed = transcript.squeeze_challenge::<AssignedExt<F>>(l)?;
                let nonce = transcript.read::<AssignedNative<F>>(l, native, &())?;
                let values = [seed.0[0].clone(), seed.0[1].clone(), nonce];
                let digest = chips.poseidon.hash_leaf(l, native, &values)?;
                let bits = chips.low_bits(l, &digest[0], POW_BITS)?;
                guard.zeros.extend(bits.into_iter().map(AssignedNative::from));
            }

            // The sampled positions, their leaves and points.
            let num_queries = S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS>::num_queries(i);
            let bits = (0..num_queries)
                .map(|_| {
                    let x = transcript.squeeze_challenge::<AssignedNative<F>>(l)?;
                    chips.low_bits(l, &x, log_n)
                })
                .collect::<Result<Vec<_>, Error>>()?;
            let positions: Option<Vec<usize>> = (bits.iter())
                .map(|bits| {
                    let value = Value::<Vec<bool>>::from_iter(bits.iter().map(|b| b.value()));
                    known(value).map(|b| b.iter().rev().fold(0, |acc, b| 2 * acc + *b as usize))
                })
                .collect();
            let leaves: Vec<Option<usize>> = match &positions {
                Some(p) => p.iter().map(|p| Some(p >> LOG_FOLDING)).collect(),
                None => vec![None; num_queries],
            };
            let leaf_positions =
                positions.as_ref().map(|p| p.iter().map(|p| p >> LOG_FOLDING).collect());
            // `g · ω^bitrev(leaf · K)`, the point of the first position of every leaf.
            let leaf_bases: Vec<F> = (0..log_n - LOG_FOLDING)
                .map(|t| omega.pow_vartime([1u64 << (log_n - 1 - LOG_FOLDING - t)]))
                .collect();
            let low_bases: Vec<F> =
                (0..LOG_FOLDING).map(|u| omega.pow_vartime([1u64 << (log_n - 1 - u)])).collect();
            let firsts = (bits.iter())
                .map(|b| chips.pow_bits(l, &generator, &b[LOG_FOLDING as usize..], &leaf_bases))
                .collect::<Result<Vec<_>, Error>>()?;

            // The values of `f_i` at the sampled positions, in the first round.
            let mut sampled = vec![];
            if i == 0 {
                let mut rows: Vec<Vec<Vec<AssignedNative<F>>>> = vec![vec![]; num_queries];
                for commitment in &deep.groups {
                    let width = commitment.labels.len();
                    let opened = parse_openings(
                        &positions,
                        log_n,
                        transcript,
                        |t, _| {
                            (0..width)
                                .map(|_| t.read_unabsorbed::<F>().unwrap_or_default())
                                .collect()
                        },
                        <P as MerkleHash<F>>::hash_leaf,
                    );
                    for (j, b) in bits.iter().enumerate() {
                        let o = opened.get(j);
                        let values: Vec<_> = (0..width)
                            .map(|c| Value::known(o.map_or(F::ZERO, |o| o.values[c])))
                            .collect();
                        let values = native.assign_many(l, &values)?;
                        let path = chips.assign_path(
                            l,
                            o.and_then(|o| o.path.as_ref()),
                            log_n as usize,
                        )?;
                        chips.check_path(l, &values, b, &path, &commitment.root, &mut guard)?;
                        rows[j].push(values);
                    }
                }
                for (j, b) in bits.iter().enumerate() {
                    let x =
                        chips.pow_bits(l, &firsts[j], &b[..LOG_FOLDING as usize], &low_bases)?;
                    sampled.push(deep.eval(l, chips, &x, &rows[j], &mut guard)?);
                }
            }

            // The opened leaves of `f_i`.
            let sampled_values: Vec<Option<E>> = sampled.iter().map(|v| known(v.value())).collect();
            let opened = parse_openings(
                &leaf_positions,
                log_n - LOG_FOLDING,
                transcript,
                |t, leaf| {
                    (leaf * arity..(leaf + 1) * arity)
                        .map(|pos| {
                            let j =
                                positions.as_ref().and_then(|p| p.iter().position(|q| *q == pos));
                            match j {
                                Some(j) if i == 0 => sampled_values[j].unwrap_or_default(),
                                _ => t.read_unabsorbed::<E>().unwrap_or_default(),
                            }
                        })
                        .collect()
                },
                |v: &[E]| {
                    let coords: Vec<F> = v.iter().flat_map(|e| [e.c0, e.c1]).collect();
                    <P as MerkleHash<F>>::hash_leaf(&coords)
                },
            );
            let mut folds = vec![];
            let mut points = vec![];
            for (j, b) in bits.iter().enumerate() {
                let o = opened.get(j);
                let values: Vec<E> =
                    (0..arity).map(|s| o.map_or(E::ZERO, |o| o.values[s])).collect();
                let mut values = chips.assign_exts(l, &values)?;
                if i == 0 {
                    // The value at the sampled position is that of the DEEP quotient.
                    let mut selected = values.clone();
                    for bit in &b[..LOG_FOLDING as usize] {
                        selected = (selected.chunks(2))
                            .map(|pair| ext.select(l, bit, &pair[1], &pair[0]))
                            .collect::<Result<_, _>>()?;
                    }
                    guard.push_ext(&ext.sub(l, &selected[0], &sampled[j])?);
                }
                let coords: Vec<_> = values.iter().flat_map(|v| v.0.clone()).collect();
                let path = chips.assign_path(
                    l,
                    o.and_then(|o| o.path.as_ref()),
                    (log_n - LOG_FOLDING) as usize,
                )?;
                chips.check_path(
                    l,
                    &coords,
                    &b[LOG_FOLDING as usize..],
                    &path,
                    &root,
                    &mut guard,
                )?;
                if let Some(quotient) = &quotient {
                    values =
                        quotient.eval_leaf(l, chips, &firsts[j], log_n, &values, &mut guard)?;
                }
                let (fold, point) =
                    self.fold_leaf(l, values, &beta, &firsts[j], log_n, &mut guard)?;
                folds.push(fold);
                points.push(point);
            }

            match next {
                Some((next_root, r_out, value)) => {
                    let r = transcript.squeeze_challenge::<AssignedExt<F>>(l)?;
                    quotient = Some(Quotient::new(
                        l, chips, r_out, &value, points, &leaves, &folds, r, &mut guard,
                    )?);
                    root = next_root;
                }
                None => {
                    for (point, fold) in points.iter().zip(&folds) {
                        let value = chips.eval_coeffs(l, &last, point)?;
                        guard.push_ext(&ext.sub(l, &value, fold)?);
                    }
                }
            }
        }
        Ok(guard)
    }

    /// The fold by `beta` of the values of a leaf whose first position has the
    /// point `first`, and the point of the fold, `first^K`.
    fn fold_leaf(
        &self,
        l: &mut impl Layouter<F>,
        mut values: Vec<AssignedExt<F>>,
        beta: &AssignedExt<F>,
        first: &AssignedNative<F>,
        log_n: u32,
        guard: &mut StirGuard,
    ) -> Result<(AssignedExt<F>, AssignedNative<F>), Error> {
        let chips = &self.chips;
        let (native, ext) = (&chips.native, &chips.ext);
        let half = E::from(F::TWO_INV);
        let mut first = first.clone();
        let mut first_inv = chips.inv_base(l, &first, guard)?;
        let mut beta = beta.clone();
        let mut log_n = log_n;
        while values.len() > 1 {
            values = (0..values.len() / 2)
                .map(|s| {
                    let (a, b) = (&values[2 * s], &values[2 * s + 1]);
                    let c_inv = subgroup_point(log_n, 2 * s).invert().unwrap();
                    let x_inv = native.mul_by_constant(l, &first_inv, c_inv)?;
                    let diff = ext.sub(l, a, b)?;
                    let scaled = ext.scale(l, &diff, &x_inv)?;
                    let product = ext.mul(l, &beta, &scaled, None)?;
                    ext.linear_combination(
                        l,
                        &[(half, a.clone()), (half, b.clone()), (half, product)],
                        E::ZERO,
                    )
                })
                .collect::<Result<_, Error>>()?;
            first = native.mul(l, &first, &first, None)?;
            first_inv = native.mul(l, &first_inv, &first_inv, None)?;
            beta = ext.mul(l, &beta, &beta, None)?;
            log_n -= 1;
        }
        Ok((values.pop().unwrap(), first))
    }
}

#[cfg(test)]
mod tests {
    use midnight_proofs::{
        circuit::SimpleFloorPlanner,
        dev::{MockProver, cost_model::circuit_model_with},
        plonk::{
            Advice, Circuit, Column, ConstraintSystem, Fixed, VerifyingKey, create_proof,
            keygen_pk, keygen_vk_with_k, prepare,
        },
        poly::{
            Coeff, EvaluationDomain, Polynomial, ProverQuery, VerifierQuery,
            commitment::{Guard, PolynomialCommitmentScheme},
            fri::FriCommitment,
        },
        transcript::{CircuitTranscript, Transcript},
        utils::arithmetic::eval_polynomial,
    };
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    use super::*;
    use crate::{
        hash::poseidon_goldilocks::{PoseidonGoldilocksConfig, WIDTH},
        instructions::PublicInputInstructions,
        testing_utils::FromScratch,
        verifier::{AssignedVk, VerifierGadget},
    };

    /// Two groups of polynomials, the first opened at two points.
    #[derive(Clone)]
    struct TestCircuit<
        const LOG_BLOWUP: u32,
        const LOG_FOLDING: u32,
        const POW_BITS: u32,
        const K: u32,
    > {
        roots: Vec<Digest>,
        labels: Vec<Vec<PolynomialLabel>>,
        /// The (group, label, point, eval) of every query.
        queries: Vec<(usize, PolynomialLabel, E, E)>,
        proof: Vec<u8>,
    }

    impl<const LOG_BLOWUP: u32, const LOG_FOLDING: u32, const POW_BITS: u32, const K: u32>
        Circuit<F> for TestCircuit<LOG_BLOWUP, LOG_FOLDING, POW_BITS, K>
    {
        type Config = (
            <NativeGadget<F> as FromScratch<F>>::Config,
            PoseidonGoldilocksConfig,
        );
        type FloorPlanner = SimpleFloorPlanner;
        type Params = ();

        fn without_witnesses(&self) -> Self {
            self.clone()
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
            let instances = [meta.instance_column(), meta.instance_column()];
            let mut advice: Vec<Column<Advice>> =
                (0..WIDTH).map(|_| meta.advice_column()).collect();
            let mut fixed: Vec<Column<Fixed>> = (0..WIDTH).map(|_| meta.fixed_column()).collect();
            advice.iter().for_each(|c| meta.enable_equality(*c));
            let native =
                NativeGadget::configure_from_scratch(meta, &mut advice, &mut fixed, &instances);
            let poseidon_advice = core::array::from_fn(|_| meta.advice_column());
            let poseidon = PoseidonGoldilocksChip::configure(meta, poseidon_advice);
            (native, poseidon)
        }

        fn synthesize(
            &self,
            (native, poseidon): Self::Config,
            mut layouter: impl Layouter<F>,
        ) -> Result<(), Error> {
            type S<const A: u32, const B: u32, const C: u32> = StirPCS<A, B, C, P>;
            let native = NativeGadget::new_from_scratch(&native);
            let poseidon = PoseidonGoldilocksChip::new(poseidon);
            let chips = StirChips::new(&native, &poseidon, K);
            let l = &mut layouter;
            let commitments = (self.roots.iter().zip(&self.labels))
                .map(|(root, labels)| {
                    let value = Value::known(FriCommitment::new(*root, labels.clone()));
                    S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS>::assign_commitment(
                        l, &chips, value, labels,
                    )
                })
                .collect::<Result<Vec<_>, Error>>()?;
            let mut points: Vec<(E, AssignedExt<F>)> = vec![];
            let mut queries = vec![];
            for (group, label, point, eval) in &self.queries {
                let point = match points.iter().find(|(p, _)| p == point) {
                    Some((_, assigned)) => assigned.clone(),
                    None => {
                        let assigned = chips.ext().assign(l, Value::known(*point))?;
                        points.push((*point, assigned.clone()));
                        assigned
                    }
                };
                let eval = chips.ext().assign(l, Value::known(*eval))?;
                queries.push(crate::verifier::pcs::VerifierQuery::new(
                    &point,
                    &commitments[*group],
                    label.clone(),
                    &eval,
                ));
            }
            let mut transcript = PoseidonGoldilocksTranscriptGadget::new(&poseidon, &native);
            transcript.init_with_proof(l, Value::known(self.proof.clone()))?;
            let guard = <S<LOG_BLOWUP, LOG_FOLDING, POW_BITS> as InCircuitPCS<F>>::multi_prepare(
                l,
                &chips,
                &native,
                &queries,
                &mut transcript,
            )?;
            guard.assert(l, &native)?;
            native.load_from_scratch(l)
        }
    }

    fn test_circuit<
        const LOG_BLOWUP: u32,
        const LOG_FOLDING: u32,
        const POW_BITS: u32,
        const K: u32,
    >() -> TestCircuit<LOG_BLOWUP, LOG_FOLDING, POW_BITS, K> {
        type S<const A: u32, const B: u32, const C: u32> = StirPCS<A, B, C, P>;
        let mut rng = ChaCha8Rng::seed_from_u64(0xc0ffee);
        let params =
            <S<LOG_BLOWUP, LOG_FOLDING, POW_BITS> as PolynomialCommitmentScheme<F>>::gen_params(K);
        let domain = EvaluationDomain::<F>::new(1, K);
        let poly = |rng: &mut ChaCha8Rng| -> Polynomial<F, Coeff> {
            domain.coeff_from_vec((0..1 << K).map(|_| F::random(&mut *rng)).collect())
        };
        let labels = vec![
            vec![PolynomialLabel::Advice(0), PolynomialLabel::Advice(1)],
            vec![PolynomialLabel::Fixed(0)],
        ];
        let polys = [vec![poly(&mut rng), poly(&mut rng)], vec![poly(&mut rng)]];
        let commitments: Vec<FriCommitment> = (polys.iter().zip(&labels))
            .map(|(p, l)| {
                S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS>::commit_many(
                    &params,
                    &p.iter().collect::<Vec<_>>(),
                    l,
                )
            })
            .collect();
        let [x, y] = [(); 2].map(|_| E::random(&mut rng));
        let opened = [(0, 0, x), (0, 1, x), (1, 0, x), (0, 0, y)];
        let mut transcript = CircuitTranscript::<P>::init();
        let prover_queries: Vec<_> = (opened.iter())
            .map(|(g, i, z)| ProverQuery::new(&labels[*g], &polys[*g], *z, labels[*g][*i].clone()))
            .collect();
        S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS>::multi_open(
            &params,
            &prover_queries,
            &mut transcript,
        )
        .unwrap();
        let proof = transcript.finalize();

        let queries: Vec<_> = (opened.iter())
            .map(|(g, i, z)| {
                (
                    *g,
                    labels[*g][*i].clone(),
                    *z,
                    eval_polynomial(&polys[*g][*i], *z),
                )
            })
            .collect();
        let verifier_queries: Vec<_> = (queries.iter())
            .map(|(g, label, z, e)| {
                VerifierQuery::<F, S<LOG_BLOWUP, LOG_FOLDING, POW_BITS>>::new(
                    *z,
                    &commitments[*g],
                    label.clone(),
                    *e,
                )
            })
            .collect();
        let mut transcript = CircuitTranscript::<P>::init_from_bytes(&proof);
        assert!(
            <S<LOG_BLOWUP, LOG_FOLDING, POW_BITS> as PolynomialCommitmentScheme<F>>::multi_prepare(
                K,
                &verifier_queries,
                &mut transcript
            )
            .is_ok()
        );

        TestCircuit {
            roots: commitments.iter().map(|c| *c.root()).collect(),
            labels,
            queries,
            proof,
        }
    }

    fn run_test<
        const LOG_BLOWUP: u32,
        const LOG_FOLDING: u32,
        const POW_BITS: u32,
        const K: u32,
    >() {
        let circuit = test_circuit::<LOG_BLOWUP, LOG_FOLDING, POW_BITS, K>();
        let model = circuit_model_with(&circuit, 0, |n| 32 * n.min(1));
        println!("STIR verifier: {} rows, k = {}", model.rows, model.k);
        // A failed check may be detected at synthesis, as its value is known.
        let run = |circuit: &TestCircuit<LOG_BLOWUP, LOG_FOLDING, POW_BITS, K>| {
            let prover = MockProver::run(&circuit.clone(), vec![vec![], vec![]]);
            prover.is_ok_and(|p| p.verify().is_ok())
        };
        assert!(run(&circuit));

        let mut wrong_eval = circuit.clone();
        wrong_eval.queries[2].3 += E::ONE;
        assert!(!run(&wrong_eval));

        for i in [
            0,
            circuit.proof.len() / 3,
            circuit.proof.len() / 2,
            circuit.proof.len() - 1,
        ] {
            let mut altered = circuit.clone();
            altered.proof[i] ^= 1;
            assert!(!run(&altered), "altered byte {i} accepted");
        }
    }

    /// Proves knowledge of `x` such that `x^3 + x + 5` is the public input.
    #[derive(Clone, Default)]
    struct InnerCircuit(Value<F>);

    impl Circuit<F> for InnerCircuit {
        type Config = <NativeGadget<F> as FromScratch<F>>::Config;
        type FloorPlanner = SimpleFloorPlanner;
        type Params = ();

        fn without_witnesses(&self) -> Self {
            InnerCircuit::default()
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
            let instances = [meta.instance_column(), meta.instance_column()];
            NativeGadget::configure_from_scratch(meta, &mut vec![], &mut vec![], &instances)
        }

        fn synthesize(&self, config: Self::Config, mut l: impl Layouter<F>) -> Result<(), Error> {
            let native = NativeGadget::new_from_scratch(&config);
            let x = native.assign(&mut l, self.0)?;
            let x3 = native.pow(&mut l, &x, 3)?;
            let y = native.linear_combination(&mut l, &[(F::ONE, x3), (F::ONE, x)], F::from(5))?;
            native.constrain_as_public_input(&mut l, &y)?;
            native.load_from_scratch(&mut l)
        }
    }

    /// Verifies a proof of [`InnerCircuit`] with the verifier gadget.
    #[derive(Clone)]
    struct PlonkCircuit<const K: u32> {
        vk: VerifyingKey<F, StirPCS<3, 2, 4, P>>,
        instance: F,
        proof: Vec<u8>,
    }

    impl<const K: u32> Circuit<F> for PlonkCircuit<K> {
        type Config = <TestCircuit<3, 2, 4, K> as Circuit<F>>::Config;
        type FloorPlanner = SimpleFloorPlanner;
        type Params = ();

        fn without_witnesses(&self) -> Self {
            self.clone()
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
            TestCircuit::<3, 2, 4, K>::configure(meta)
        }

        fn synthesize(
            &self,
            (native, poseidon): Self::Config,
            mut layouter: impl Layouter<F>,
        ) -> Result<(), Error> {
            let l = &mut layouter;
            let native = NativeGadget::new_from_scratch(&native);
            let poseidon = PoseidonGoldilocksChip::new(poseidon);
            let chips = StirChips::new(&native, &poseidon, K);
            let verifier = VerifierGadget::<F, StirPCS<3, 2, 4, P>>::new(&chips, &native);
            let vk = verifier.assign_vk_as_public_input(l, Value::known(&self.vk), self.vk.cs())?;
            let instance = native.assign(l, Value::known(self.instance))?;
            let mut transcript = PoseidonGoldilocksTranscriptGadget::new(&poseidon, &native);
            transcript.init_with_proof(l, Value::known(self.proof.clone()))?;
            let guard = verifier.prepare(l, &vk, &[], &[&[], &[instance]], &mut transcript)?;
            guard.assert(l, &native)?;
            native.load_from_scratch(l)
        }
    }

    #[test]
    fn test_verify_plonk_proof() {
        const K: u32 = 10;
        type S = StirPCS<3, 2, 4, P>;
        let params = <S as PolynomialCommitmentScheme<F>>::gen_params(K);
        let vk = keygen_vk_with_k(&params, &InnerCircuit::default(), K).unwrap();
        let pk = keygen_pk(vk.clone(), &InnerCircuit::default()).unwrap();
        let x = F::from(3);
        let instance = x * x * x + x + F::from(5);
        let mut transcript = CircuitTranscript::<P>::init();
        let rng = ChaCha8Rng::seed_from_u64(0);
        let circuit = InnerCircuit(Value::known(x));
        create_proof::<F, S, _, _>(
            &params,
            &pk,
            &circuit,
            0,
            &[&[], &[instance]],
            &mut transcript,
            rng,
        )
        .unwrap();
        let proof = transcript.finalize();
        let mut transcript = CircuitTranscript::<P>::init_from_bytes(&proof);
        let guard = prepare::<F, S, _>(&vk, &[], &[&[], &[instance]], &mut transcript).unwrap();
        assert!(guard.verify(&()).is_ok());

        let circuit = PlonkCircuit::<K> {
            vk: vk.clone(),
            instance,
            proof,
        };
        let model = circuit_model_with(&circuit, 0, |n| 32 * n.min(1));
        println!("PLONK verifier: {} rows, k = {}", model.rows, model.k);
        let public_inputs = AssignedVk::<F, S>::as_public_input(&vk);
        let run = |circuit: &PlonkCircuit<K>| {
            let prover = MockProver::run(circuit, vec![vec![], public_inputs.clone()]);
            prover.is_ok_and(|p| p.verify().is_ok())
        };
        assert!(run(&circuit));

        let mut wrong_instance = circuit.clone();
        wrong_instance.instance += F::ONE;
        assert!(!run(&wrong_instance));

        for i in [0, circuit.proof.len() / 2, circuit.proof.len() - 1] {
            let mut altered = circuit.clone();
            altered.proof[i] ^= 1;
            assert!(!run(&altered), "altered byte {i} accepted");
        }
    }

    #[test]
    fn test_stir_verifier() {
        run_test::<3, 2, 4, 13>();
    }

    /// Small domains, so that positions are repeated.
    #[test]
    fn test_stir_verifier_repeated_positions() {
        run_test::<2, 1, 0, 10>();
    }
}
