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
use midnight_curves::{
    ff_ext::ExtensionField,
    goldilocks::{Goldilocks as F, GoldilocksExt2 as E},
};
use midnight_proofs::{
    circuit::{Layouter, Value},
    plonk::Error,
    poly::{
        PolynomialLabel,
        fri::{
            FriCommitment, OpeningSets,
            merkle::{Digest, MerkleHash, digest_elements, elements_digest, expand_multi_path},
            opening_sets,
        },
        stir::StirPCS,
    },
    transcript::{Hashable, PoseidonGoldilocks as P},
};
pub use transcript::PoseidonGoldilocksTranscriptGadget;

use crate::{
    field::{AssignedExt, AssignedNative, ExtChip, ExtInstructions, NativeGadget},
    hash::poseidon_goldilocks::{
        AssignedDigest, LINEAR_FACTOR_SLOTS, LOG_MAX_FOLDING, PoseidonGoldilocksChip,
    },
    instructions::{
        ArithInstructions, AssertionInstructions, AssignmentInstructions, BinaryInstructions,
        ControlFlowInstructions, DecompositionInstructions,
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

/// The checks of an opening proof, as values that must be zero and pairs of
/// values that must be equal.
#[derive(Clone, Debug, Default)]
pub struct StirGuard {
    zeros: Vec<AssignedNative<F>>,
    equal: Vec<(AssignedNative<F>, AssignedNative<F>)>,
}

impl StirGuard {
    /// The pairs of values that must be equal, where `zero` is a cell
    /// constrained to zero.
    pub fn checks(&self, zero: &AssignedNative<F>) -> Vec<(AssignedNative<F>, AssignedNative<F>)> {
        let zeros = self.zeros.iter().map(|z| (z.clone(), zero.clone()));
        zeros.chain(self.equal.iter().cloned()).collect()
    }

    /// Asserts that the checks pass.
    pub fn assert(
        &self,
        layouter: &mut impl Layouter<F>,
        native: &NativeGadget<F>,
    ) -> Result<(), Error> {
        let zero = native.assign_fixed(layouter, F::ZERO)?;
        (self.checks(&zero).iter()).try_for_each(|(a, b)| native.assert_equal(layouter, a, b))
    }

    fn push_ext(&mut self, x: &AssignedExt<F>) {
        self.zeros.extend(x.0.iter().cloned());
    }

    fn push_equal_ext(&mut self, x: &AssignedExt<F>, y: &AssignedExt<F>) {
        self.equal.extend(x.0.iter().cloned().zip(y.0.iter().cloned()));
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
            ext: ExtChip::with_mul(native, poseidon.ext_mul()),
            poseidon: poseidon.clone(),
            k,
        }
    }

    /// The chips with the arithmetic of coordinate `i` of the extension on
    /// `coordinates[i]`, as in [`ExtChip::with_coordinate_natives`].
    pub fn with_coordinate_natives(mut self, coordinates: Vec<NativeGadget<F>>) -> Self {
        self.ext = self.ext.with_coordinate_natives(coordinates);
        self
    }

    /// The native gadget.
    pub fn native(&self) -> &NativeGadget<F> {
        &self.native
    }

    /// The extension chip.
    pub fn ext(&self) -> &ExtChip<F> {
        &self.ext
    }

    /// The product of `a` and `b` in the extension.
    fn mul(
        &self,
        l: &mut impl Layouter<F>,
        a: &AssignedExt<F>,
        b: &AssignedExt<F>,
    ) -> Result<AssignedExt<F>, Error> {
        self.ext.mul(l, a, b, None)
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
        let one = self.mul(l, x, &inv)?;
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

    /// The cells of `values`, recording that `root` is the root of the tree
    /// in which their leaf has the path `siblings` at the index of `bits`.
    fn check_path(
        &self,
        l: &mut impl Layouter<F>,
        values: &[Value<F>],
        bits: &[AssignedBit<F>],
        siblings: &[Value<[F; 4]>],
        cap: &Cap,
        guard: &mut StirGuard,
    ) -> Result<Vec<AssignedNative<F>>, Error> {
        let zero = self.native.assign_fixed(l, F::ZERO)?;
        let one = self.native.assign_fixed(l, F::ONE)?;
        let (bits, top) = bits.split_at(siblings.len());
        let (computed, cells) =
            self.poseidon.leaf_root(l, (&zero, &one), values, bits, siblings)?;
        for (a, b) in computed.iter().zip(cap.select(l, self, top)?) {
            guard.equal.push((a.clone(), b));
        }
        Ok(cells)
    }

    /// The cap of `2^log_cap` digests `cap` (default digests if unknown) of the
    /// tree of root `root`.
    fn assign_cap(
        &self,
        l: &mut impl Layouter<F>,
        cap: Option<&Vec<Digest>>,
        log_cap: u32,
        root: &AssignedDigest,
        guard: &mut StirGuard,
    ) -> Result<Cap, Error> {
        let nodes = (0..1usize << log_cap)
            .map(|i| {
                let d = digest_elements(&cap.and_then(|c| c.get(i).copied()).unwrap_or_default());
                let cells = self.native.assign_many(l, &d.map(Value::known))?;
                Ok(cells.try_into().unwrap())
            })
            .collect::<Result<Vec<AssignedDigest>, Error>>()?;
        let mut layer = nodes.clone();
        while layer.len() > 1 {
            layer = (layer.chunks(2))
                .map(|pair| self.poseidon.hash_node(l, &self.native, &pair[0], &pair[1]))
                .collect::<Result<_, _>>()?;
        }
        guard.equal.extend(layer[0].iter().cloned().zip(root.iter().cloned()));
        Ok(Cap(nodes))
    }

    /// The digests of `path`, or `depth` default digests.
    fn path_values(path: Option<&Vec<Digest>>, depth: usize) -> Vec<Value<[F; 4]>> {
        (0..depth)
            .map(|d| {
                Value::known(digest_elements(
                    &path.and_then(|p| p.get(d).copied()).unwrap_or_default(),
                ))
            })
            .collect()
    }

    /// The polynomials of coefficients `polys` at `x`, at most two.
    fn eval_coeffs(
        &self,
        l: &mut impl Layouter<F>,
        polys: &[&[AssignedExt<F>]],
        x: &AssignedNative<F>,
    ) -> Result<Vec<AssignedExt<F>>, Error> {
        let zero = self.native.assign_fixed(l, F::ZERO)?;
        self.poseidon.horner(l, &zero, polys, x)
    }
}

/// The nodes of a Merkle tree at the depth of its cap, left to right.
struct Cap(Vec<AssignedDigest>);

impl Cap {
    /// The node of index `Σ_j 2^j bits_j`.
    fn select(
        &self,
        l: &mut impl Layouter<F>,
        chips: &StirChips,
        bits: &[AssignedBit<F>],
    ) -> Result<Vec<AssignedNative<F>>, Error> {
        // Pairs of elements of a digest as elements of the extension, whose
        // coordinates are selected on different native chips.
        let mut layer: Vec<Vec<AssignedExt<F>>> = (self.0.iter())
            .map(|d| d.chunks(2).map(|c| AssignedExt(c.to_vec())).collect())
            .collect();
        for bit in bits {
            layer = (layer.chunks(2))
                .map(|pair| {
                    (pair[1].iter().zip(&pair[0]))
                        .map(|(x, y)| chips.ext.select(l, bit, x, y))
                        .collect::<Result<_, _>>()
                })
                .collect::<Result<_, Error>>()?;
        }
        Ok(layer.remove(0).into_iter().flat_map(|e| e.0).collect())
    }
}

/// The polynomials of an opening set of [`Deep`]: the indices of its points,
/// the `(group, column)` of every polynomial, the power of `α` of the last
/// one, and the negated divided differences `-N[z_0, ..., z_i]` of the
/// evaluations of `N = Σ_j α^j f_j` at the points `z_i`.
struct DeepSet {
    points: Vec<usize>,
    polys: Vec<(usize, usize)>,
    scale: AssignedExt<F>,
    neg_differences: Vec<AssignedExt<F>>,
}

/// The in-circuit view of the DEEP quotient of the queries, as in the
/// out-of-circuit verifier.
struct Deep<'a> {
    groups: Vec<&'a StirCommitment>,
    alpha: AssignedExt<F>,
    points: Vec<AssignedExt<F>>,
    sets: Vec<DeepSet>,
}

impl<'a> Deep<'a> {
    fn new(
        l: &mut impl Layouter<F>,
        chips: &StirChips,
        queries: &[StirQuery<'a>],
        alpha: &AssignedExt<F>,
        guard: &mut StirGuard,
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
        let OpeningSets { points, sets } =
            opening_sets(positions.iter().zip(queries).map(|(pos, q)| (*pos, q.point.0.clone())));
        let points: Vec<_> = points.into_iter().map(AssignedExt).collect();
        let mut alpha_j = chips.ext.assign_fixed(l, E::ONE)?;
        let mut deep_sets = vec![];
        for (set, polys) in sets {
            let mut alphas = vec![];
            for _ in &polys {
                alphas.push(alpha_j.clone());
                alpha_j = chips.mul(l, &alpha_j, alpha)?;
            }
            alphas.reverse();
            let mut differences = vec![];
            for i in 0..set.len() {
                let terms = (polys.iter().zip(&alphas))
                    .map(|(qs, alpha_j)| chips.mul(l, alpha_j, &queries[qs[i]].eval))
                    .collect::<Result<Vec<_>, _>>()?;
                let terms: Vec<_> = terms.into_iter().map(|t| (E::ONE, t)).collect();
                differences.push(chips.ext.linear_combination(l, &terms, E::ZERO)?);
            }
            for k in 1..set.len() {
                for i in (k..set.len()).rev() {
                    let dz = chips.ext.sub(l, &points[set[i]], &points[set[i - k]])?;
                    let inv = chips.inv_ext(l, &dz, guard)?;
                    let dv = chips.ext.sub(l, &differences[i], &differences[i - 1])?;
                    differences[i] = chips.mul(l, &dv, &inv)?;
                }
            }
            deep_sets.push(DeepSet {
                points: set,
                polys: polys.iter().map(|qs| positions[qs[0]]).collect(),
                scale: alphas.pop().expect("an opening set has a polynomial"),
                neg_differences: (differences.iter())
                    .map(|d| chips.ext.neg(l, d))
                    .collect::<Result<_, _>>()?,
            });
        }
        Ok(Deep {
            groups: by_labels.into_values().collect(),
            alpha: alpha.clone(),
            points,
            sets: deep_sets,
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
        let x_ext = chips.ext.embed(l, x)?;
        let invs = (self.points.iter())
            .map(|z| {
                let denominator = chips.ext.sub(l, &x_ext, z)?;
                chips.inv_ext(l, &denominator, guard)
            })
            .collect::<Result<Vec<_>, Error>>()?;
        let zero = chips.native.assign_fixed(l, F::ZERO)?;
        let mut sum: Option<AssignedExt<F>> = None;
        for set in &self.sets {
            // `N[x, z_0, ..., z_i] = (N[x, z_0, ..., z_{i-1}] - c_i) / (x - z_i)`.
            let coeffs: Vec<_> = set.polys.iter().map(|(g, c)| rows[*g][*c].clone()).collect();
            let q = chips.poseidon.ext_horner(l, &zero, &self.alpha, &coeffs)?;
            let mut q = chips.mul(l, &q, &set.scale)?;
            for (p, neg_c) in set.points.iter().zip(&set.neg_differences) {
                q = chips.ext.add(l, &q, neg_c)?;
                q = chips.mul(l, &q, &invs[*p])?;
            }
            sum = Some(match sum {
                Some(s) => chips.ext.add(l, &s, &q)?,
                None => q,
            });
        }
        Ok(sum.expect("there is a query"))
    }
}

/// The verifier's view of `f_{i+1}`, from the values of `g_i` at the
/// out-of-domain point and at the points of the opened leaves, of which the
/// repeated ones are excluded: `f_{i+1}(x) = (g_i(x) - Ans(x)) / D(x)` times
/// the degree correction, where `D = (X - r_out) V`, `V` vanishes at the
/// points, and `Ans = B (X - r_out) + w_out V` interpolates the values.
struct Quotient {
    /// The coefficients of `B`, and of factors of `V`.
    b: Vec<AssignedExt<F>>,
    v: Vec<Vec<AssignedExt<F>>>,
    r_out: AssignedExt<F>,
    weight_out: AssignedExt<F>,
    r: AssignedExt<F>,
    /// The bits of the number of points plus one, and `r` to that power.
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
            let product = match j {
                0 => one.clone(),
                _ => {
                    let pad = native.add_constant(l, a, -F::ONE)?;
                    chips.poseidon.product_of_differences(l, (&one, &pad), a, &points[..j])?
                }
            };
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
        let zero: AssignedNative<F> = native.assign_fixed(l, F::ZERO)?;

        // `V`, the product of `kept · X + t`, which is `X - a` if kept and `1`
        // otherwise.
        let factors = (points.iter().zip(&kept))
            .map(|(a, kept)| {
                let t = native.add_and_mul(
                    l,
                    (-F::ONE, kept),
                    (F::ZERO, a),
                    (F::ZERO, a),
                    F::ONE,
                    -F::ONE,
                )?;
                Ok((kept.clone(), t))
            })
            .collect::<Result<Vec<_>, Error>>()?;
        let v = (factors.chunks(LINEAR_FACTOR_SLOTS - 1))
            .map(|chunk| {
                let v = chips.poseidon.linear_factors(l, (&zero, &one), chunk)?;
                Ok(v.into_iter().map(|c| AssignedExt(vec![c, zero.clone()])).collect())
            })
            .collect::<Result<Vec<_>, Error>>()?;

        // `B`, witnessed, of degree less than the number `m` of kept points,
        // with `B(a) (a - r_out)` the fold at every kept point `a`.
        let is_kept: Vec<bool> = (0..points.len())
            .map(|j| !leaves[j].is_some_and(|leaf| leaves[..j].contains(&Some(leaf))))
            .collect();
        let values = Value::<Vec<F>>::from_iter(points.iter().map(|a| a.value().copied()))
            .zip(Value::<Vec<E>>::from_iter(folds.iter().map(|f| f.value())))
            .zip(r_out.value());
        let b_values = values.map(|((a, folds), r_out)| interpolate(&a, &is_kept, &folds, r_out));
        let b_coords: Vec<_> = (0..points.len() * 2)
            .map(|t| b_values.as_ref().map(|b| b[t / 2].coord(t % 2)))
            .collect();
        let b_coords = native.assign_many(l, &b_coords)?;
        let b: Vec<_> = b_coords.chunks(2).map(|c| AssignedExt(c.to_vec())).collect();
        for (j, a) in points.iter().enumerate() {
            let b_a = chips.eval_coeffs(l, &[&b], a)?.remove(0);
            chips.poseidon.assert_interpolation(l, (&kept[j], a), &b_a, &r_out, &folds[j])?;
        }
        // The coefficients of `B` from `m` on are zero: `above[k] = [k ≥ m]`,
        // monotone, with as many ones as repeated points.
        let m = is_kept.iter().filter(|k| **k).count();
        let above = (0..points.len())
            .map(|k| native.assign(l, Value::known(k >= m)))
            .collect::<Result<Vec<AssignedBit<F>>, Error>>()?;
        let terms: Vec<_> = (above.iter().map(|b| (F::ONE, b.clone().into())))
            .chain(repeated.iter().map(|b| (-F::ONE, b.clone().into())))
            .collect();
        let count = native.linear_combination(l, &terms, F::ZERO)?;
        native.assert_equal_to_fixed(l, &count, F::ZERO)?;
        let mut pairs = vec![];
        for (k, bit) in above.iter().enumerate() {
            let bit: AssignedNative<F> = bit.clone().into();
            if let Some(next) = above.get(k + 1) {
                pairs.push((bit.clone(), native.not(l, next)?.into()));
            }
            pairs.extend(b[k].0.iter().map(|c| (bit.clone(), c.clone())));
        }
        let triples: Vec<_> = pairs.into_iter().map(|(a, b)| (a, b, zero.clone())).collect();
        chips.poseidon.assert_zero_products(l, &triples)?;

        let mut product_out = ext_one.clone();
        for (b, rep) in points.iter().zip(&repeated) {
            let b_ext = ext.embed(l, b)?;
            let diff = ext.sub(l, &r_out, &b_ext)?;
            let factor = chips.ext.select(l, rep, &ext_one, &diff)?;
            product_out = chips.mul(l, &product_out, &factor)?;
        }
        let inv_out = chips.inv_ext(l, &product_out, guard)?;
        let weight_out = chips.mul(l, value, &inv_out)?;

        // The number of points plus one, `2 + Σ (1 - repeated)`.
        let terms: Vec<_> = repeated.iter().map(|b| (-F::ONE, b.clone().into())).collect();
        let exponent = native.linear_combination(l, &terms, F::from(points.len() as u64 + 2))?;
        let num_bits = (points.len() as u32 + 3).next_power_of_two().trailing_zeros() + 1;
        let exponent_bits = chips.low_bits(l, &exponent, num_bits)?;
        let mut r_power = ext_one.clone();
        for bit in exponent_bits.iter().rev() {
            r_power = chips.mul(l, &r_power, &r_power)?;
            let multiplied = chips.mul(l, &r_power, &r)?;
            r_power = chips.ext.select(l, bit, &multiplied, &r_power)?;
        }

        Ok(Quotient {
            b,
            v,
            r_out,
            weight_out,
            r,
            exponent_bits,
            r_power,
        })
    }

    /// `c^(e + 1)` for the points `c` of the subgroup of order `arity`, in
    /// bit-reversed order.
    fn coset_powers(
        &self,
        l: &mut impl Layouter<F>,
        chips: &StirChips,
        arity: usize,
    ) -> Result<Vec<AssignedNative<F>>, Error> {
        let one = chips.native.assign_fixed(l, F::ONE)?;
        let log_arity = arity.trailing_zeros();
        (0..arity)
            .map(|s| {
                let c = subgroup_point(log_arity, s);
                let bases: Vec<F> =
                    (0..self.exponent_bits.len()).map(|t| c.pow_vartime([1u64 << t])).collect();
                chips.pow_bits(l, &one, &self.exponent_bits, &bases)
            })
            .collect()
    }

    /// `f_{i+1}` at the points of a leaf of the domain of size `2^log_n`,
    /// whose first point is `first`, for the values `values` of `g_i`
    /// there.
    fn eval_leaf(
        &self,
        l: &mut impl Layouter<F>,
        chips: &StirChips,
        first: &AssignedNative<F>,
        log_n: u32,
        (values, coset_powers): (&[AssignedExt<F>], &[AssignedNative<F>]),
        guard: &mut StirGuard,
    ) -> Result<Vec<AssignedExt<F>>, Error> {
        let native = &chips.native;
        let consts: Vec<F> = (0..values.len()).map(|s| subgroup_point(log_n, s)).collect();

        // `first^(e + 1)`, then `x^(e + 1)` at every point `x = first · c`.
        let mut first_power = native.assign_fixed(l, F::ONE)?;
        for bit in self.exponent_bits.iter().rev() {
            first_power = native.mul(l, &first_power, &first_power, None)?;
            let multiplied = native.mul(l, &first_power, first, None)?;
            first_power = native.select(l, bit, &multiplied, &first_power)?;
        }
        let polys: Vec<_> = std::iter::once(&self.b).chain(&self.v).map(Vec::as_slice).collect();
        let xs = (consts.iter().map(|c| native.mul_by_constant(l, first, *c)))
            .collect::<Result<Vec<_>, Error>>()?;
        let zero = native.assign_fixed(l, F::ZERO)?;
        // The values of the polynomials, per point.
        let evals: Vec<Vec<AssignedExt<F>>> = if values.len() == 1 << LOG_MAX_FOLDING
            && polys.iter().all(|p| p.len() <= 2 << LOG_MAX_FOLDING)
        {
            let evals = (polys.iter().map(|p| chips.poseidon.coset_eval(l, &zero, p, first)))
                .collect::<Result<Vec<_>, Error>>()?;
            (0..values.len())
                .map(|s| evals.iter().map(|e| e[s].clone()).collect())
                .collect()
        } else {
            (xs.iter())
                .map(|x| {
                    (polys.chunks(2).map(|pair| chips.poseidon.horner(l, &zero, pair, x)))
                        .collect::<Result<Vec<_>, Error>>()
                        .map(|e| e.concat())
                })
                .collect::<Result<_, Error>>()?
        };
        (values.iter().zip(xs).zip(evals).enumerate())
            .map(|(s, ((value, x), mut evals))| {
                let b = evals.remove(0);
                let v = (evals.iter().skip(1))
                    .try_fold(evals[0].clone(), |acc, e| chips.mul(l, &acc, e))?;

                // `(g_i(x) - Ans(x)) / D(x)` times `(1 - (r x)^(e + 1)) / (1 - r x)`.
                let (f, z) = chips.poseidon.quotient_point(
                    l,
                    (&x, (&first_power, &coset_powers[s])),
                    (&self.r, &self.r_power),
                    (&self.r_out, &self.weight_out),
                    (&b, &v),
                    value,
                )?;
                guard.push_ext(&z);
                Ok(f)
            })
            .collect()
    }
}

/// The coefficients, `points.len()` of them, of the polynomial of least
/// degree that is `folds[j] / (points[j] - r_out)` at every kept point.
fn interpolate(points: &[F], kept: &[bool], folds: &[E], r_out: E) -> Vec<E> {
    let mut b = vec![E::ZERO; points.len()];
    for (j, a) in points.iter().enumerate().filter(|(j, _)| kept[*j]) {
        // `Π_k (X - a_k) / (a - a_k)` over the other kept points.
        let mut basis = vec![F::ONE];
        let mut denominator = F::ONE;
        for (_, a_k) in points.iter().enumerate().filter(|(k, _)| kept[*k] && *k != j) {
            basis.insert(0, F::ZERO);
            for m in 0..basis.len() - 1 {
                basis[m] = basis[m] - *a_k * basis[m + 1];
            }
            denominator *= *a - a_k;
        }
        let scale = folds[j] * (E::from(*a) - r_out).invert().unwrap_or(E::ZERO);
        let scale = scale * E::from(denominator.invert().unwrap_or(F::ZERO));
        b.iter_mut().zip(&basis).for_each(|(b, c)| *b += scale * E::from(*c));
    }
    b
}

/// The opening of a leaf at a sampled position: the position's bits, and the
/// leaf's values and path, as parsed off-circuit.
struct Opened<T> {
    values: Vec<T>,
    path: Option<Vec<Digest>>,
}

/// Parses the openings of the leaves of `positions` (if known) and their
/// multi-path with a cap of `2^log_cap` nodes, as written by the prover, and
/// returns those of every position, with paths up to the cap, and the cap.
/// `read_leaf` reads the values of a leaf, and `coords` gives the elements
/// of `F` its digest hashes.
fn parse_openings<V: Clone, T: InCircuitTranscript<F>>(
    positions: &Option<Vec<usize>>,
    (depth, log_cap): (u32, u32),
    transcript: &mut T,
    mut read_leaf: impl FnMut(&mut T, usize) -> Vec<V>,
    coords: impl Fn(&[V]) -> Vec<F>,
) -> (Vec<Opened<V>>, Option<Vec<Digest>>)
where
    FriCommitment: Hashable<T::Hash>,
{
    let Some(positions) = positions else {
        return (vec![], None);
    };
    let mut distinct = positions.clone();
    distinct.sort_unstable();
    distinct.dedup();
    let values: Vec<Vec<V>> = distinct.iter().map(|p| read_leaf(transcript, *p)).collect();
    let digests = P::hash_leaves(&values.iter().map(|v| coords(v)).collect::<Vec<_>>());
    let leaves: Vec<_> = distinct.iter().copied().zip(digests).collect();
    let read_digest = || transcript.read_unabsorbed::<FriCommitment>().map(|c| *c.root());
    let expanded = expand_multi_path::<F, P>(depth, log_cap, &leaves, read_digest);
    let (paths, cap) = expanded.map(|(_, paths, cap)| (paths, cap)).unzip();
    let opened = (positions.iter())
        .map(|p| {
            let i = distinct.binary_search(p).unwrap();
            Opened {
                values: values[i].clone(),
                path: paths.as_ref().map(|paths| paths[i].clone()),
            }
        })
        .collect();
    (opened, cap)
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
        let deep = Deep::new(l, chips, queries, &alpha, &mut guard)?;
        let mut root = transcript.read::<StirCommitment>(l, chips, &[])?.root;
        let mut quotient: Option<(Quotient, Vec<AssignedNative<F>>)> = None;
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
            let pow_bits = S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS>::pow_bits(i);
            if pow_bits > 0 {
                let seed = transcript.squeeze_challenge::<AssignedExt<F>>(l)?;
                let nonce = transcript.read::<AssignedNative<F>>(l, native, &())?;
                let values = [seed.0[0].clone(), seed.0[1].clone(), nonce];
                let digest = chips.poseidon.hash_leaf(l, native, &values)?;
                let bits = chips.low_bits(l, &digest[0], pow_bits)?;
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
                let log_cap = S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS>::log_cap(log_n);
                for commitment in &deep.groups {
                    let width = commitment.labels.len();
                    let (opened, cap) = parse_openings(
                        &positions,
                        (log_n, log_cap),
                        transcript,
                        |t, _| {
                            (0..width)
                                .map(|_| t.read_unabsorbed::<F>().unwrap_or_default())
                                .collect()
                        },
                        |v: &[F]| v.to_vec(),
                    );
                    let cap =
                        chips.assign_cap(l, cap.as_ref(), log_cap, &commitment.root, &mut guard)?;
                    for (j, b) in bits.iter().enumerate() {
                        let o = opened.get(j);
                        let values: Vec<_> = (0..width)
                            .map(|c| Value::known(o.map_or(F::ZERO, |o| o.values[c])))
                            .collect();
                        let depth = (log_n - log_cap) as usize;
                        let path = StirChips::path_values(o.and_then(|o| o.path.as_ref()), depth);
                        let values = chips.check_path(l, &values, b, &path, &cap, &mut guard)?;
                        rows[j].push(values);
                    }
                }
                for (j, b) in bits.iter().enumerate() {
                    let x =
                        chips.pow_bits(l, &firsts[j], &b[..LOG_FOLDING as usize], &low_bases)?;
                    let value = deep.eval(l, chips, &x, &rows[j], &mut guard)?;
                    sampled.push((x, value));
                }
            }

            // The opened leaves of `f_i`.
            let sampled_values: Vec<Option<E>> =
                sampled.iter().map(|(_, v)| known(v.value())).collect();
            let depth = log_n - LOG_FOLDING;
            let log_cap = S::<LOG_BLOWUP, LOG_FOLDING, POW_BITS>::log_cap(depth);
            let (opened, cap) = parse_openings(
                &leaf_positions,
                (depth, log_cap),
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
                |v: &[E]| v.iter().flat_map(|e| [e.c0, e.c1]).collect(),
            );
            let cap = chips.assign_cap(l, cap.as_ref(), log_cap, &root, &mut guard)?;
            let mut folds = vec![];
            let mut points = vec![];
            for (j, b) in bits.iter().enumerate() {
                let o = opened.get(j);
                let values: Vec<E> =
                    (0..arity).map(|s| o.map_or(E::ZERO, |o| o.values[s])).collect();
                let coords: Vec<_> =
                    values.iter().flat_map(|v| (0..2).map(|i| Value::known(v.coord(i)))).collect();
                let path = StirChips::path_values(
                    o.and_then(|o| o.path.as_ref()),
                    (depth - log_cap) as usize,
                );
                let bits = &b[LOG_FOLDING as usize..];
                let coords = chips.check_path(l, &coords, bits, &path, &cap, &mut guard)?;
                let mut values: Vec<_> =
                    coords.chunks(2).map(|c| AssignedExt(c.to_vec())).collect();
                let first = (&firsts[j], &chips.inv_base(l, &firsts[j], &mut guard)?);
                if i == 0 {
                    // The value at the sampled position, that of the interpolant of the
                    // leaf at its point, is that of the DEEP quotient.
                    let point = ext.embed(l, &sampled[j].0)?;
                    let (selected, _) = chips.poseidon.fold(l, &values, &point, first)?;
                    guard.push_equal_ext(&selected, &sampled[j].1);
                }
                if let Some((quotient, powers)) = &quotient {
                    values = quotient.eval_leaf(
                        l,
                        chips,
                        &firsts[j],
                        log_n,
                        (&values, powers),
                        &mut guard,
                    )?;
                }
                let (fold, point) = chips.poseidon.fold(l, &values, &beta, first)?;
                folds.push(fold);
                points.push(point);
            }

            match next {
                Some((next_root, r_out, value)) => {
                    let r = transcript.squeeze_challenge::<AssignedExt<F>>(l)?;
                    let next = Quotient::new(
                        l, chips, r_out, &value, points, &leaves, &folds, r, &mut guard,
                    )?;
                    let powers = next.coset_powers(l, chips, arity)?;
                    quotient = Some((next, powers));
                    root = next_root;
                }
                None => {
                    for (point, fold) in points.iter().zip(&folds) {
                        let value = chips.eval_coeffs(l, &[&last], point)?.remove(0);
                        guard.push_equal_ext(&value, fold);
                    }
                }
            }
        }
        Ok(guard)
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
