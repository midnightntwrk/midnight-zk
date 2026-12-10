use std::marker::PhantomData;

use ff::PrimeField;
use group::ff::Field;
use midnight_curves::ff_ext::{ExtensionField, WithExtension};
use rayon::iter::{IntoParallelIterator, IntoParallelRefIterator, ParallelIterator};

use super::{ConstraintSystem, Expression};
use crate::{
    plonk::{Any, argument},
    poly::{Coeff, FftDomain, Polynomial, PolynomialLabel, PolynomialRepresentation, Rotation},
    utils::arithmetic::parallelize,
};

#[inline]
pub(crate) fn get_rotation_idx(idx: usize, rot: i32, log_scale: u32, log_n: u32) -> usize {
    let mask = (1usize << log_n) - 1;
    idx.wrapping_add(((rot as isize) << log_scale) as usize) & mask
}

/// Value used in a calculation
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd)]
pub enum ValueSource {
    /// This is a constant value
    Constant(usize),
    /// This is an intermediate value
    Intermediate(usize),
    /// This is a fixed column
    Fixed(usize, usize),
    /// This is an advice (witness) column
    Advice(usize, usize),
    /// This is an instance (external) column
    Instance(usize, usize),
    /// beta
    Beta(),
    /// theta
    Theta(),
    /// trash challenge
    TrashChallenge(),
}

impl Default for ValueSource {
    fn default() -> Self {
        ValueSource::Constant(0)
    }
}

/// Calculation
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Calculation {
    /// This is an addition
    Add(ValueSource, ValueSource),
    /// This is a subtraction
    Sub(ValueSource, ValueSource),
    /// This is a product
    Mul(ValueSource, ValueSource),
    /// This is a square
    Square(ValueSource),
    /// This is a double
    Double(ValueSource),
    /// This is a negation
    Negate(ValueSource),
    /// This is Horner's rule: `val = a; val = val * c + b[]`
    Horner(ValueSource, Vec<ValueSource>, ValueSource),
    /// This is a simple assignment
    Store(ValueSource),
}

/// Wraps a `GraphEvaluator` for lookups with named handles to the evaluator
/// outputs.
#[derive(Clone, Debug)]
pub struct LookupGraphEvaluator<F: PrimeField> {
    /// The underlying computation graph
    pub graph: GraphEvaluator<F>,
    /// Value containing the sum of partial products, Σⱼ ∏_{k≠j}(fₖ + β)
    pub sum_partial_products: ValueSource,
    /// Value containing the product, ∏ⱼ(fⱼ + β)
    pub product: ValueSource,
    /// Value containing the compressed table value (t + β)
    pub table: ValueSource,
    /// Selector of the lookup argument
    pub selector: ValueSource,
}

/// Evaluator
#[derive(Clone, Debug)]
pub struct Evaluator<F: PrimeField> {
    ///  Custom gates evaluation
    pub custom_gates: GraphEvaluator<F>,
    /// Flattened custom gates for fast evaluation.
    pub custom_gates_flat: FlatGraphEvaluator<F>,
    ///  Lookups evaluation (one Vec per BatchedArgument, one entry per
    /// flattened arg)
    pub lookups: Vec<Vec<LookupGraphEvaluator<F>>>,
    /// Flattened lookup evaluators (parallel to `lookups`).
    pub lookups_flat: Vec<Vec<FlatGraphEvaluator<F>>>,
    ///  Trashcans evaluation
    pub trashcans: Vec<GraphEvaluator<F>>,
    /// Flattened trash evaluators (parallel to `trashcans`).
    pub trashcans_flat: Vec<FlatGraphEvaluator<F>>,
}

/// GraphEvaluator
#[derive(Clone, Debug)]
pub struct GraphEvaluator<F: PrimeField> {
    /// Constants
    pub constants: Vec<F>,
    /// Rotations
    pub rotations: Vec<i32>,
    /// Calculations
    pub calculations: Vec<CalculationInfo>,
    /// Number of intermediates
    pub num_intermediates: usize,
}

/// CalculationInfo
#[derive(Clone, Debug)]
pub struct CalculationInfo {
    /// Calculation
    pub calculation: Calculation,
    /// Target
    pub target: usize,
}

// ---------------------------------------------------------------------------
// Flattened graph evaluator — pre-resolves all ValueSource lookups into
// unified buffer indices for a tighter evaluation loop.
// ---------------------------------------------------------------------------

/// Operation kind for the flattened evaluator.
#[derive(Clone, Copy, Debug)]
#[repr(u8)]
pub enum FlatOpKind {
    Add,
    Sub,
    Mul,
    Square,
    Double,
    Negate,
    /// Fused multiply-add: `dst = a * b + c`. Used for Horner steps.
    MulAdd,
}

/// A single flattened operation. All operands are indices into the unified
/// values buffer — no enum dispatch needed at evaluation time.
#[derive(Clone, Copy, Debug)]
pub struct FlatOp {
    pub kind: FlatOpKind,
    pub dst: u32,
    /// Source operands (indices into the values buffer).
    /// - Binary ops use `a` and `b`.
    /// - Unary ops use `a` only.
    /// - MulAdd uses `a`, `b`, and `c`.
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

/// Number of named global slots in the values buffer
/// (beta, theta, trash_challenge).
const NUM_CHALLENGE_SLOTS: usize = 3;

/// Tag values for [`ColumnRead::col_type`].
const COL_TYPE_FIXED: u8 = 0;
const COL_TYPE_ADVICE: u8 = 1;
const COL_TYPE_INSTANCE: u8 = 2;

/// Column read: load a value from a polynomial column at a rotated index.
#[derive(Clone, Copy, Debug)]
pub struct ColumnRead {
    /// One of [`COL_TYPE_FIXED`], [`COL_TYPE_ADVICE`], [`COL_TYPE_INSTANCE`].
    pub col_type: u8,
    /// Column index within its type.
    pub col_idx: u16,
    /// Index into the rotations array (for Fixed/Advice/Instance).
    /// For Challenge: the challenge index.
    pub rot_idx: u8,
    /// Destination index in the values buffer.
    pub dst: u32,
}

/// Pre-flattened graph for fast evaluation. Built from a [`GraphEvaluator`]
/// at keygen time via [`GraphEvaluator::flatten`].
///
/// The values buffer layout (with `S = NUM_CHALLENGE_SLOTS`):
/// ```text
/// [0 .. C)                   constants (static)
/// [C .. C+S)                 beta, theta, trash_challenge
/// [C+S .. C+S+R)             column read results (loaded per element)
/// [C+S+R .. C+S+R+I)         intermediates (computed per element)
/// ```
#[derive(Clone, Debug)]
pub struct FlatGraphEvaluator<F> {
    /// Pre-loaded constants (copied into values buffer once per prove).
    pub constants: Vec<F>,
    /// Rotation values (same as GraphEvaluator::rotations).
    pub rotations: Vec<i32>,
    /// Column reads to perform at the start of each element.
    pub column_reads: Vec<ColumnRead>,
    /// Flattened operations.
    pub ops: Vec<FlatOp>,
    /// Total values buffer length.
    pub values_len: usize,
    /// Index offsets for named slots.
    pub beta_idx: u32,
    pub theta_idx: u32,
    pub trash_challenge_idx: u32,
    /// Index of the final result.
    pub result_idx: u32,
    /// Slots of the outputs of the graph, if any.
    pub outputs: Vec<u32>,
}

impl<F: PrimeField> GraphEvaluator<F> {
    /// Convert this graph into a flattened evaluator for faster evaluation.
    pub fn flatten(&self) -> FlatGraphEvaluator<F> {
        let num_constants = self.constants.len();
        let challenge_offset = num_constants;
        let beta_idx = challenge_offset as u32;
        let theta_idx = (challenge_offset + 1) as u32;
        let trash_challenge_idx = (challenge_offset + 2) as u32;

        let column_read_offset = challenge_offset + NUM_CHALLENGE_SLOTS;

        // First pass: collect column reads and assign their buffer indices.
        let mut column_reads = Vec::new();
        let mut column_read_map: Vec<(ValueSource, u32)> = Vec::new();

        /// Walk a single [`Calculation`] and collect every column-style
        /// [`ValueSource`] it reads (Fixed, Advice, Instance, Challenge) into
        /// the shared dedup map and descriptor list.
        ///
        /// For each such source seen for the first time, a [`ColumnRead`]
        /// descriptor is appended to `column_reads` and the `(source, dst)`
        /// pair is recorded in `reads`, where `dst` is the source's slot in
        /// the unified values buffer (`base_offset + reads.len()` at the time
        /// of insertion). Subsequent occurrences of the same source are
        /// deduplicated so each distinct column access maps to a single slot.
        ///
        /// `reads` and `column_reads` are threaded across all calculations of
        /// the graph so indices stay consistent after flattening. Non-column
        /// sources (constants, intermediates, challenges-like globals such as
        /// beta/theta/y) are ignored here — those are resolved later by
        /// `resolve`.
        fn find_column_reads(
            calc: &Calculation,
            reads: &mut Vec<(ValueSource, u32)>,
            column_reads: &mut Vec<ColumnRead>,
            base_offset: usize,
        ) {
            let mut check = |vs: &ValueSource| {
                if matches!(
                    vs,
                    ValueSource::Fixed(..) | ValueSource::Advice(..) | ValueSource::Instance(..)
                ) && !reads.iter().any(|(v, _)| *v == *vs)
                {
                    let dst = (base_offset + reads.len()) as u32;
                    let cr = match *vs {
                        ValueSource::Fixed(c, r) => ColumnRead {
                            col_type: COL_TYPE_FIXED,
                            col_idx: c as u16,
                            rot_idx: r as u8,
                            dst,
                        },
                        ValueSource::Advice(c, r) => ColumnRead {
                            col_type: COL_TYPE_ADVICE,
                            col_idx: c as u16,
                            rot_idx: r as u8,
                            dst,
                        },
                        ValueSource::Instance(c, r) => ColumnRead {
                            col_type: COL_TYPE_INSTANCE,
                            col_idx: c as u16,
                            rot_idx: r as u8,
                            dst,
                        },
                        _ => unreachable!(),
                    };
                    column_reads.push(cr);
                    reads.push((*vs, dst));
                }
            };

            match calc {
                Calculation::Add(a, b) | Calculation::Sub(a, b) | Calculation::Mul(a, b) => {
                    check(a);
                    check(b);
                }
                Calculation::Square(a)
                | Calculation::Double(a)
                | Calculation::Negate(a)
                | Calculation::Store(a) => {
                    check(a);
                }
                Calculation::Horner(s, parts, f) => {
                    check(s);
                    check(f);
                    for p in parts {
                        check(p);
                    }
                }
            }
        }

        for calc_info in &self.calculations {
            find_column_reads(
                &calc_info.calculation,
                &mut column_read_map,
                &mut column_reads,
                column_read_offset,
            );
        }

        let num_column_reads = column_reads.len();
        let intermediates_offset = column_read_offset + num_column_reads;

        // Resolve a ValueSource to a values-buffer index.
        let resolve = |vs: &ValueSource| -> u32 {
            match *vs {
                ValueSource::Constant(idx) => idx as u32,
                ValueSource::Intermediate(idx) => (intermediates_offset + idx) as u32,
                ValueSource::Beta() => beta_idx,
                ValueSource::Theta() => theta_idx,
                ValueSource::TrashChallenge() => trash_challenge_idx,
                ValueSource::Fixed(..) | ValueSource::Advice(..) | ValueSource::Instance(..) => {
                    column_read_map.iter().find(|(v, _)| *v == *vs).unwrap().1
                }
            }
        };

        // Second pass: flatten calculations into FlatOps.
        let mut ops = Vec::with_capacity(self.calculations.len() * 2);

        for calc_info in &self.calculations {
            let dst = (intermediates_offset + calc_info.target) as u32;
            match &calc_info.calculation {
                Calculation::Add(a, b) => ops.push(FlatOp {
                    kind: FlatOpKind::Add,
                    dst,
                    a: resolve(a),
                    b: resolve(b),
                    c: 0,
                }),
                Calculation::Sub(a, b) => ops.push(FlatOp {
                    kind: FlatOpKind::Sub,
                    dst,
                    a: resolve(a),
                    b: resolve(b),
                    c: 0,
                }),
                Calculation::Mul(a, b) => ops.push(FlatOp {
                    kind: FlatOpKind::Mul,
                    dst,
                    a: resolve(a),
                    b: resolve(b),
                    c: 0,
                }),
                Calculation::Square(v) => ops.push(FlatOp {
                    kind: FlatOpKind::Square,
                    dst,
                    a: resolve(v),
                    b: 0,
                    c: 0,
                }),
                Calculation::Double(v) => ops.push(FlatOp {
                    kind: FlatOpKind::Double,
                    dst,
                    a: resolve(v),
                    b: 0,
                    c: 0,
                }),
                Calculation::Negate(v) => ops.push(FlatOp {
                    kind: FlatOpKind::Negate,
                    dst,
                    a: resolve(v),
                    b: 0,
                    c: 0,
                }),
                Calculation::Store(v) => {
                    // Store is a copy from a column/constant/etc into an intermediate.
                    // In the flattened format, the column read is pre-loaded, so this
                    // is just a copy: dst = src.
                    let src = resolve(v);
                    // Optimization: if dst == src, skip the copy. Otherwise emit Add with 0.
                    // NOTE: This is relying in the first constant being  0, should be reviewed.
                    if dst != src {
                        ops.push(FlatOp {
                            kind: FlatOpKind::Add,
                            dst,
                            a: src,
                            b: 0, // Constant(0) = F::ZERO, add identity.
                            c: 0,
                        });
                    }
                }
                Calculation::Horner(start, parts, factor) => {
                    let start_idx = resolve(start);
                    let factor_idx = resolve(factor);
                    // First: dst = start_value.
                    if dst != start_idx {
                        ops.push(FlatOp {
                            kind: FlatOpKind::Add,
                            dst,
                            a: start_idx,
                            b: 0,
                            c: 0,
                        });
                    }
                    // Then: dst = dst * factor + part[i].
                    for part in parts {
                        ops.push(FlatOp {
                            kind: FlatOpKind::MulAdd,
                            dst,
                            a: dst,
                            b: factor_idx,
                            c: resolve(part),
                        });
                    }
                }
            }
        }

        let values_len = intermediates_offset + self.num_intermediates;
        let result_idx = ops.last().map_or(0, |op| op.dst);

        FlatGraphEvaluator {
            constants: self.constants.clone(),
            rotations: self.rotations.clone(),
            column_reads,
            ops,
            values_len,
            beta_idx,
            theta_idx,
            trash_challenge_idx,
            result_idx,
            outputs: vec![],
        }
    }
}

impl<F: PrimeField> FlatGraphEvaluator<F> {
    /// This evaluator with outputs the values in slots `outputs` (before
    /// compaction), and its intermediate values in as few slots as possible, a
    /// slot being reused once its value is not read anymore.
    pub fn compact(mut self, outputs: &[u32]) -> Self {
        let offset = (self.constants.len() + NUM_CHALLENGE_SLOTS + self.column_reads.len()) as u32;
        let mut last_use = vec![0; self.values_len];
        for (i, op) in self.ops.iter().enumerate() {
            [op.a, op.b, op.c, op.dst].iter().for_each(|&j| last_use[j as usize] = i);
        }
        outputs.iter().for_each(|&j| last_use[j as usize] = usize::MAX);
        let (mut slot, mut free, mut len) = (vec![u32::MAX; self.values_len], vec![], offset);
        for (i, op) in self.ops.iter_mut().enumerate() {
            for j in [&mut op.a, &mut op.b, &mut op.c] {
                if *j >= offset {
                    let old = *j as usize;
                    *j = slot[old];
                    if last_use[old] == i {
                        free.push(slot[old]);
                        last_use[old] = usize::MAX - 1;
                    }
                }
            }
            let d = op.dst as usize;
            if slot[d] == u32::MAX {
                slot[d] = free.pop().unwrap_or_else(|| {
                    len += 1;
                    len - 1
                });
            }
            op.dst = slot[d];
        }
        self.outputs = (outputs.iter())
            .map(|&j| if j < offset { j } else { slot[j as usize] })
            .collect();
        self.values_len = len as usize;
        self
    }

    /// [`Self::evaluate_chunk`] with AVX-512, on 8 points at once.
    ///
    /// # Safety
    ///
    /// `F` must be `Goldilocks`.
    #[cfg(all(target_arch = "x86_64", feature = "dev-curves"))]
    #[target_feature(enable = "avx512f")]
    #[allow(unsafe_code)]
    unsafe fn evaluate_chunk_x8<E: ExtensionField<F>, Repr: PolynomialRepresentation>(
        &self,
        y_powers: &[E],
        output: &mut [E],
        start: usize,
        columns: [&[Polynomial<F, Repr>]; 3],
        rot_strides: &[usize],
        mask: usize,
    ) {
        use core::arch::x86_64::*;

        use midnight_curves::goldilocks::avx512::{self as avx, V};
        // SAFETY: `F` is `Goldilocks`, a `u64`.
        let to_u64 = |x: &F| unsafe { core::mem::transmute_copy::<F, u64>(x) };
        let m = self.outputs.len();
        let weights: Vec<Vec<V>> = (0..E::DEGREE)
            .map(|j| (0..m).map(|k| avx::splat(to_u64(&y_powers[m - 1 - k].coord(j)))).collect())
            .collect();
        let mut base = vec![_mm512_setzero_si512(); self.values_len];
        for (v, c) in base.iter_mut().zip(&self.constants) {
            *v = avx::splat(to_u64(c));
        }
        for pos in (0..output.len()).step_by(8) {
            for cr in &self.column_reads {
                let col = &columns[cr.col_type as usize][cr.col_idx as usize].values;
                let r = (start + pos).wrapping_add(rot_strides[cr.rot_idx as usize]) & mask;
                let ptr = if r + 8 <= col.len() {
                    col[r..].as_ptr()
                } else {
                    &std::array::from_fn::<F, 8, _>(|b| col[(r + b) & mask]) as *const F
                };
                // SAFETY: `ptr` points to 8 elements.
                base[cr.dst as usize] = unsafe { _mm512_loadu_si512(ptr.cast()) };
            }
            for op in &self.ops {
                let (a, b, c) = (
                    base[op.a as usize],
                    base[op.b as usize],
                    base[op.c as usize],
                );
                base[op.dst as usize] = match op.kind {
                    FlatOpKind::Add => avx::add(a, b),
                    FlatOpKind::Sub => avx::sub(a, b),
                    FlatOpKind::Mul => avx::mul(a, b),
                    FlatOpKind::Square => avx::square(a),
                    FlatOpKind::Double => avx::add(a, a),
                    FlatOpKind::Negate => avx::sub(_mm512_setzero_si512(), a),
                    FlatOpKind::MulAdd => avx::mul_add(a, b, c),
                };
            }
            let mut coords = vec![[F::ZERO; 8]; E::DEGREE];
            for (j, w) in weights.iter().enumerate() {
                let sum =
                    avx::dot(self.outputs.iter().zip(w).map(|(&k, w)| (base[k as usize], *w)));
                // SAFETY: `coords[j]` holds 8 elements.
                unsafe { _mm512_storeu_si512(coords[j].as_mut_ptr().cast(), sum) };
            }
            for (b, out) in output[pos..].iter_mut().take(8).enumerate() {
                let point: Vec<F> = coords.iter().map(|c| c[b]).collect();
                *out = *out * y_powers[m] + E::from_coords(&point);
            }
        }
    }

    /// Resolve a `ValueSource::Intermediate` handle to a flat buffer index.
    /// Used to read specific outputs (e.g., lookup's sum_partial_products)
    /// from the values buffer after evaluation.
    pub fn resolve_idx(&self, vs: ValueSource) -> usize {
        match vs {
            ValueSource::Intermediate(idx) => {
                let intermediates_offset =
                    self.constants.len() + NUM_CHALLENGE_SLOTS + self.column_reads.len();
                intermediates_offset + idx
            }
            _ => panic!("resolve_idx only supports Intermediate, got {vs:?}"),
        }
    }

    /// Create a fresh values buffer, pre-filled with constants.
    pub fn new_values_buffer<E: ExtensionField<F>>(
        &self,
        beta: &E,
        theta: &E,
        trash_challenge: &E,
    ) -> Vec<E> {
        let mut values = vec![E::ZERO; self.values_len];
        for (value, constant) in values.iter_mut().zip(self.constants.iter()) {
            *value = E::from(*constant);
        }
        values[self.beta_idx as usize] = *beta;
        values[self.theta_idx as usize] = *theta;
        values[self.trash_challenge_idx as usize] = *trash_challenge;
        values
    }

    /// Evaluate the graph at one domain element. The `values` buffer is reused
    /// across elements (only column reads and intermediates are overwritten).
    #[inline]
    #[allow(clippy::too_many_arguments)]
    pub fn evaluate<E: ExtensionField<F>, B: PolynomialRepresentation>(
        &self,
        values: &mut [E],
        fixed: &[Polynomial<F, B>],
        advice: &[Polynomial<F, B>],
        instance: &[Polynomial<F, B>],
        rotations: &[usize],
    ) -> E {
        // Step 1: Load column values into the buffer.
        for cr in &self.column_reads {
            values[cr.dst as usize] = E::from(match cr.col_type {
                COL_TYPE_FIXED => fixed[cr.col_idx as usize][rotations[cr.rot_idx as usize]],
                COL_TYPE_ADVICE => advice[cr.col_idx as usize][rotations[cr.rot_idx as usize]],
                COL_TYPE_INSTANCE => instance[cr.col_idx as usize][rotations[cr.rot_idx as usize]],
                _ => unreachable!(),
            });
        }

        // Step 2: Evaluate flattened operations.
        for op in &self.ops {
            let d = op.dst as usize;
            values[d] = match op.kind {
                FlatOpKind::Add => values[op.a as usize] + values[op.b as usize],
                FlatOpKind::Sub => values[op.a as usize] - values[op.b as usize],
                FlatOpKind::Mul => values[op.a as usize] * values[op.b as usize],
                FlatOpKind::Square => values[op.a as usize].square(),
                FlatOpKind::Double => values[op.a as usize].double(),
                FlatOpKind::Negate => -values[op.a as usize],
                FlatOpKind::MulAdd => {
                    values[op.a as usize] * values[op.b as usize] + values[op.c as usize]
                }
            };
        }

        values[self.result_idx as usize]
    }
}

impl<F: PrimeField> FlatGraphEvaluator<F> {
    /// Sets `output[i]` to `output[i] y^m + Σ_k p_k y^(m - 1 - k)` for the
    /// point of index `start + i`, where `p_0, ..., p_(m-1)` are the outputs of
    /// the graph there, given `y_powers = [1, y, ..., y^m]`. The points are
    /// evaluated `BATCH` at a time.
    #[allow(clippy::too_many_arguments)]
    pub fn evaluate_chunk<
        const BATCH: usize,
        E: ExtensionField<F>,
        Repr: PolynomialRepresentation,
    >(
        &self,
        y_powers: &[E],
        output: &mut [E],
        start: usize,
        fixed: &[Polynomial<F, Repr>],
        advice: &[Polynomial<F, Repr>],
        instance: &[Polynomial<F, Repr>],
        log_scale: u32,
        log_n: u32,
    ) {
        let mask = (1usize << log_n) - 1;
        let rot_strides: Vec<usize> = (self.rotations.iter())
            .map(|&rot| ((rot as isize) << log_scale) as usize)
            .collect();
        let mut columns = [&[][..]; 3];
        columns[COL_TYPE_FIXED as usize] = fixed;
        columns[COL_TYPE_ADVICE as usize] = advice;
        columns[COL_TYPE_INSTANCE as usize] = instance;

        #[cfg(all(target_arch = "x86_64", feature = "dev-curves"))]
        #[allow(unsafe_code)]
        if std::any::TypeId::of::<F>()
            == std::any::TypeId::of::<midnight_curves::goldilocks::Goldilocks>()
            && std::is_x86_feature_detected!("avx512f")
        {
            // SAFETY: `F` is `Goldilocks` and AVX-512 is available.
            return unsafe {
                self.evaluate_chunk_x8(y_powers, output, start, columns, &rot_strides, mask)
            };
        }

        let m = self.outputs.len();
        let mut base = vec![[F::ZERO; BATCH]; self.values_len];
        for (v, c) in base.iter_mut().zip(&self.constants) {
            *v = [*c; BATCH];
        }
        for pos in (0..output.len()).step_by(BATCH) {
            for cr in &self.column_reads {
                let col = &columns[cr.col_type as usize][cr.col_idx as usize];
                let r = (start + pos).wrapping_add(rot_strides[cr.rot_idx as usize]);
                base[cr.dst as usize] = std::array::from_fn(|b| col[(r + b) & mask]);
            }
            for op in &self.ops {
                let (a, b, c) = (
                    base[op.a as usize],
                    base[op.b as usize],
                    base[op.c as usize],
                );
                let d = &mut base[op.dst as usize];
                match op.kind {
                    FlatOpKind::Add => (0..BATCH).for_each(|i| d[i] = a[i] + b[i]),
                    FlatOpKind::Sub => (0..BATCH).for_each(|i| d[i] = a[i] - b[i]),
                    FlatOpKind::Mul => (0..BATCH).for_each(|i| d[i] = a[i] * b[i]),
                    FlatOpKind::Square => (0..BATCH).for_each(|i| d[i] = a[i].square()),
                    FlatOpKind::Double => (0..BATCH).for_each(|i| d[i] = a[i].double()),
                    FlatOpKind::Negate => (0..BATCH).for_each(|i| d[i] = -a[i]),
                    FlatOpKind::MulAdd => (0..BATCH).for_each(|i| d[i] = a[i] * b[i] + c[i]),
                }
            }
            for (b, out) in output[pos..].iter_mut().take(BATCH).enumerate() {
                let terms = self.outputs.iter().enumerate();
                *out = terms.fold(*out * y_powers[m], |acc, (k, &j)| {
                    acc + y_powers[m - 1 - k] * E::from(base[j as usize][b])
                });
            }
        }
    }
}

impl<F: PrimeField> Evaluator<F> {
    /// Creates a new evaluation structure
    pub fn new(cs: &ConstraintSystem<F>) -> Self {
        let dummy_flat = FlatGraphEvaluator {
            constants: Vec::new(),
            rotations: Vec::new(),
            column_reads: Vec::new(),
            ops: Vec::new(),
            values_len: 0,
            beta_idx: 0,
            theta_idx: 0,
            trash_challenge_idx: 0,
            result_idx: 0,
            outputs: Vec::new(),
        };
        let mut ev = Evaluator {
            custom_gates: GraphEvaluator::default(),
            custom_gates_flat: dummy_flat,
            lookups: Vec::new(),
            lookups_flat: Vec::new(),
            trashcans: Vec::new(),
            trashcans_flat: Vec::new(),
        };

        // Custom gates
        let mut parts = Vec::new();
        for gate in cs.gates.iter() {
            parts
                .extend(gate.polynomials().iter().map(|poly| ev.custom_gates.add_expression(poly)));
        }

        // Lookups
        for lookup in cs.lookups.iter() {
            let lookup = lookup.chunk_by_degree(cs.degree());
            let flat_evals = lookup
                .input_expression_chunks()
                .iter()
                .map(|chunk| {
                    let mut graph = GraphEvaluator::default();

                    // Each input expression gets compressed with θ and shifted by β
                    let compressed_inputs_cosets: Vec<_> = chunk
                        .iter()
                        .map(|expressions| {
                            let parts =
                                expressions.iter().map(|expr| graph.add_expression(expr)).collect();
                            let compressed = graph.add_calculation(Calculation::Horner(
                                ValueSource::Constant(0),
                                parts,
                                ValueSource::Theta(),
                            ));

                            graph.add_calculation(Calculation::Add(compressed, ValueSource::Beta()))
                        })
                        .collect();

                    let table_parts: Vec<_> = lookup
                        .table_expressions()
                        .iter()
                        .map(|expr| graph.add_expression(expr))
                        .collect();
                    let compressed_table_coset = graph.add_calculation(Calculation::Horner(
                        ValueSource::Constant(0),
                        table_parts,
                        ValueSource::Theta(),
                    ));

                    let partial_products = (0..compressed_inputs_cosets.len())
                        .map(|i| {
                            let mut acc =
                                graph.add_calculation(Calculation::Store(ValueSource::Constant(1)));
                            for (j, coset) in compressed_inputs_cosets.iter().enumerate() {
                                if j != i {
                                    acc = graph.add_calculation(Calculation::Mul(acc, *coset));
                                }
                            }
                            acc
                        })
                        .collect::<Vec<_>>();

                    let mut sum_partial_products =
                        graph.add_calculation(Calculation::Store(partial_products[0]));
                    let mut product =
                        graph.add_calculation(Calculation::Store(compressed_inputs_cosets[0]));
                    // Compute ∏ⱼ(fⱼ + β) and Σⱼ ∏_{k≠j}(fₖ + β)
                    for (calculation, partial_prod) in
                        compressed_inputs_cosets.into_iter().zip(partial_products).skip(1)
                    {
                        sum_partial_products = graph
                            .add_calculation(Calculation::Add(sum_partial_products, partial_prod));
                        product = graph.add_calculation(Calculation::Mul(product, calculation));
                    }

                    // Add β: compressed_table + β
                    let table = graph.add_calculation(Calculation::Add(
                        compressed_table_coset,
                        ValueSource::Beta(),
                    ));

                    let selector = graph.add_expression(lookup.selector_expression());
                    let selector = graph.add_calculation(Calculation::Store(selector));

                    LookupGraphEvaluator {
                        selector,
                        graph,
                        sum_partial_products,
                        product,
                        table,
                    }
                })
                .collect();

            ev.lookups.push(flat_evals);
        }

        // Trashcans
        for trash in cs.trashcans.iter() {
            let mut graph = GraphEvaluator::default();

            let parts = trash
                .constraint_expressions()
                .iter()
                .map(|expr| graph.add_expression(expr))
                .collect();

            graph.add_calculation(Calculation::Horner(
                ValueSource::Constant(0),
                parts,
                ValueSource::TrashChallenge(),
            ));

            ev.trashcans.push(graph);
        }

        // Flatten all graphs for faster evaluation.
        let flat = ev.custom_gates.flatten();
        let outputs: Vec<u32> = (parts.iter())
            .map(|p| match *p {
                ValueSource::Constant(i) => i as u32,
                _ => flat.resolve_idx(*p) as u32,
            })
            .collect();
        ev.custom_gates_flat = flat.compact(&outputs);
        ev.lookups_flat = ev
            .lookups
            .iter()
            .map(|batch| batch.iter().map(|le| le.graph.flatten()).collect())
            .collect();
        ev.trashcans_flat = ev.trashcans.iter().map(|g| g.flatten()).collect();
        ev
    }

    /// Evaluate numerator polynomial `nu(X)` of the quotient polynomial
    /// `h(X) = nu(X) / (X^n-1)`.
    ///
    /// Folds the proof's `(advice, instance, lookups, trashcans, permutation)`
    /// data into a `values` accumulator via the verifier challenge `y`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn evaluate_numerator<B: PolynomialRepresentation>(
        &self,
        fft_domain: &FftDomain<F>,
        cs: &ConstraintSystem<F>,
        advice: &[Polynomial<F, B>],
        instance: &[Polynomial<F, B>],
        fixed: &[Polynomial<F, B>],
        y: F::Ext,
        beta: F::Ext,
        gamma: F::Ext,
        theta: F::Ext,
        trash_challenge: F::Ext,
        phase1_committed: &argument::prover::Committed<F, Coeff>,
        phase2_committed: &argument::prover::Committed<F, Coeff>,
        l0: &Polynomial<F, B>,
        l_last: &Polynomial<F, B>,
        l_active_row: &Polynomial<F, B>,
        permutation_cosets: &[Polynomial<F, B>],
    ) -> Polynomial<F::Ext, B>
    where
        F: WithExtension,
    {
        let domain = fft_domain.domain();
        let log_scale = B::k(domain) - domain.k();
        let omega = B::omega(domain);
        let log_n = B::k(domain);
        let one = F::Ext::ONE;

        let p = &cs.permutation;

        let mut values = Polynomial::<F::Ext, B> {
            values: vec![F::Ext::ZERO; B::len(domain)],
            _marker: PhantomData,
        };

        // The `F::Ext`-valued phase-2 polynomial `label` in representation `B`,
        // from its base-field coordinates.
        let phase2_poly = |label: PolynomialLabel| {
            let coords: Vec<Polynomial<F, B>> = (argument::coordinates::<F>(label).iter())
                .map(|label| {
                    let poly = phase2_committed
                        .poly(label)
                        .expect("the phase-2 group has a polynomial for each label");
                    B::coeff_to_self(fft_domain, poly.clone())
                })
                .collect();
            argument::prover::join::<F, B>(&coords)
        };

        // Custom gates — flattened evaluator with const-generic batch size.
        // BATCH is a compile-time constant so LLVM fully unrolls the inner
        // `for b in 0..BATCH` loops, amortizing opcode dispatch across
        // BATCH elements and exposing independent Fq ops to the CPU's
        // out-of-order pipeline.
        let flat = &self.custom_gates_flat;
        let y_powers: Vec<F::Ext> = std::iter::successors(Some(one), |p| Some(*p * y))
            .take(flat.outputs.len() + 1)
            .collect();
        parallelize(&mut values, |values, start| {
            flat.evaluate_chunk::<4, F::Ext, B>(
                &y_powers, values, start, fixed, advice, instance, log_scale, log_n,
            );
        });

        // Permutations
        if !cs.permutation().columns.is_empty() {
            let blinding_factors = cs.blinding_factors();
            let last_rotation = Rotation(-((blinding_factors + 1) as i32));
            let chunk_len = cs.degree() - 2;
            let delta_start = beta * &B::g_coset(domain);

            let num_sets = cs.permutation().num_sets(cs.degree());

            let permutation_product_cosets: Vec<Polynomial<F::Ext, B>> = (0..num_sets)
                .into_par_iter()
                .map(|i| phase2_poly(PolynomialLabel::PermutationAccumulator(i)))
                .collect();

            let first_set_permutation_product_coset = permutation_product_cosets.first().unwrap();
            let last_set_permutation_product_coset = permutation_product_cosets.last().unwrap();

            // The values of the permuted columns.
            let columns: Vec<&[F]> = (p.columns.iter())
                .map(|column| match column.column_type() {
                    Any::Advice => &advice[column.index()].values[..],
                    Any::Fixed => &fixed[column.index()].values[..],
                    Any::Instance => &instance[column.index()].values[..],
                })
                .collect();

            // Permutation constraints, on blocks of rows, column by column.
            const BLOCK: usize = 64;
            parallelize(&mut values, |values, start| {
                let mut left = [F::Ext::ZERO; BLOCK];
                let mut right = [F::Ext::ZERO; BLOCK];
                let mut delta = [F::Ext::ZERO; BLOCK];
                for (b, block) in values.chunks_mut(BLOCK).enumerate() {
                    let start = start + b * BLOCK;
                    let len = block.len();
                    let rows = move || (start..start + len).enumerate();
                    let mut x = delta_start * omega.pow_vartime([start as u64]);
                    for (i, idx) in rows() {
                        let r_last = get_rotation_idx(idx, last_rotation.0, log_scale, log_n);
                        let value = &mut block[i];
                        // Enforce only for the first set.
                        // l_0(X) * (1 - z_0(X)) = 0
                        *value =
                            *value * y + (one - first_set_permutation_product_coset[idx]) * l0[idx];
                        // Enforce only for the last set.
                        // l_last(X) * (z_l(X)^2 - z_l(X)) = 0
                        let z_last = last_set_permutation_product_coset[idx];
                        *value = *value * y + (z_last * z_last - z_last) * l_last[idx];
                        // Except for the first set, enforce.
                        // l_0(X) * (z_i(X) - z_{i-1}(\omega^(last) X)) = 0
                        for set_idx in 1..num_sets {
                            *value = *value * y
                                + (permutation_product_cosets[set_idx][idx]
                                    - permutation_product_cosets[set_idx - 1][r_last])
                                    * l0[idx];
                        }
                        delta[i] = x;
                        x *= omega;
                    }
                    // And for all the sets we enforce:
                    // (1 - (l_last(X) + l_blind(X))) * (
                    //   z_i(\omega X) \prod_j (p(X) + \beta s_j(X) + \gamma)
                    // - z_i(X) \prod_j (p(X) + \delta^j \beta X + \gamma)
                    // )
                    for ((z, columns), cosets) in permutation_product_cosets
                        .iter()
                        .zip(columns.chunks(chunk_len))
                        .zip(permutation_cosets.chunks(chunk_len))
                    {
                        for (i, idx) in rows() {
                            left[i] = z[get_rotation_idx(idx, 1, log_scale, log_n)];
                            right[i] = z[idx];
                        }
                        for (column, sigma) in columns.iter().zip(cosets) {
                            for (i, idx) in rows() {
                                let v = gamma + F::Ext::from(column[idx]);
                                left[i] *= v + beta * sigma[idx];
                                right[i] *= v + delta[i];
                                delta[i] *= F::DELTA;
                            }
                        }
                        for (i, idx) in rows() {
                            block[i] = block[i] * y + (left[i] - right[i]) * l_active_row[idx];
                        }
                    }
                }
            });
        }

        // Pre-compute all lookup cosets in parallel. This trades peak memory
        // for parallelism: the FFTs for different lookups can now overlap.
        let all_lookup_cosets: Vec<_> = cs
            .lookups
            .iter()
            .map(|l| l.chunk_by_degree(cs.degree()))
            .enumerate()
            .collect::<Vec<_>>()
            .par_iter()
            .map(|(argument_index, lookup)| {
                let multiplicities_poly = phase1_committed
                    .poly(&PolynomialLabel::LogupMultiplicities(*argument_index))
                    .unwrap();

                // Compute cosets

                let multiplicities_coset =
                    B::coeff_to_self(fft_domain, multiplicities_poly.clone());

                let helper_cosets: Vec<_> = (0..lookup.input_expression_chunks.len())
                    .map(|j| phase2_poly(PolynomialLabel::LogupHelper(*argument_index, j)))
                    .collect();

                let aggregator_poly =
                    phase2_poly(PolynomialLabel::LogupAggregator(*argument_index));

                (helper_cosets, aggregator_poly, multiplicities_coset)
            })
            .collect();

        // Pre-compute all trash cosets in parallel (lookup cosets
        // are already pre-computed above).
        let trash_cosets: Vec<_> = (cs.trashcans.par_iter())
            .map(|trash| phase2_poly(PolynomialLabel::Trash(trash.argument_index)))
            .collect();

        // Pre-resolve lookup output indices for the flat evaluator.
        let lookup_output_indices: Vec<Vec<(usize, usize, usize, usize)>> = self
            .lookups
            .iter()
            .zip(self.lookups_flat.iter())
            .map(|(batch, flat_batch)| {
                batch
                    .iter()
                    .zip(flat_batch.iter())
                    .map(|(le, flat)| {
                        (
                            flat.resolve_idx(le.sum_partial_products),
                            flat.resolve_idx(le.product),
                            flat.resolve_idx(le.table),
                            flat.resolve_idx(le.selector),
                        )
                    })
                    .collect()
            })
            .collect();

        // Pre-resolve trash selector column indices.
        let trash_selector_cols: Vec<usize> = cs
            .trashcans
            .iter()
            .map(|arg| match arg.selector() {
                Expression::Fixed(query) => query.column_index(),
                _ => unreachable!(),
            })
            .collect();

        // Fused lookup + trash constraint evaluation in a single pass
        // over `values`, using flattened evaluators for reduced dispatch.
        parallelize(&mut values, |values, start| {
            // Per-thread flat values buffers for all lookups.
            let mut all_lookup_bufs: Vec<Vec<Vec<F::Ext>>> = self
                .lookups_flat
                .iter()
                .map(|batch| {
                    batch
                        .iter()
                        .map(|flat| flat.new_values_buffer(&beta, &theta, &trash_challenge))
                        .collect()
                })
                .collect();
            // Per-thread flat values buffers for all trash arguments.
            let mut trash_bufs: Vec<Vec<F::Ext>> = self
                .trashcans_flat
                .iter()
                .map(|flat| flat.new_values_buffer(&beta, &theta, &trash_challenge))
                .collect();

            let mut rot_indices = vec![
                0usize;
                self.custom_gates_flat.rotations.len().max(
                    self.lookups_flat
                        .iter()
                        .flat_map(|b| b.iter())
                        .chain(self.trashcans_flat.iter())
                        .map(|f| f.rotations.len())
                        .max()
                        .unwrap_or(0)
                )
            ];

            for (i, value) in values.iter_mut().enumerate() {
                let idx = start + i;
                let r_next = get_rotation_idx(idx, 1, log_scale, log_n);

                // --- Lookup constraints ---
                for (n, (helper_cosets, aggregator_coset, multiplicities_coset)) in
                    all_lookup_cosets.iter().enumerate()
                {
                    *value = *value * y + aggregator_coset[idx] * (l0[idx] + l_last[idx]);

                    let mut sum_helpers = F::Ext::ZERO;
                    let mut table_value = F::Ext::ZERO;
                    let mut selector = F::Ext::ZERO;
                    let flat_batch = &self.lookups_flat[n];
                    let output_batch = &lookup_output_indices[n];
                    let bufs = &mut all_lookup_bufs[n];

                    for (fi, flat) in flat_batch.iter().enumerate() {
                        for (ri, rot) in flat.rotations.iter().enumerate() {
                            rot_indices[ri] = get_rotation_idx(idx, *rot, log_scale, log_n);
                        }
                        flat.evaluate::<F::Ext, B>(
                            &mut bufs[fi],
                            fixed,
                            advice,
                            instance,
                            &rot_indices,
                        );

                        let (spp_idx, prod_idx, tbl_idx, sel_idx) = output_batch[fi];
                        let sum_partial_products = bufs[fi][spp_idx];
                        let product = bufs[fi][prod_idx];

                        // We only resolve the table and selector in the first batch
                        if fi == 0 {
                            table_value = bufs[fi][tbl_idx];
                            selector = bufs[fi][sel_idx];
                        }

                        // Helper constraint: h(X) · ∏ⱼ(fⱼ(X) + β) = Σⱼ ∏_{k≠j}(fₖ(X) + β)
                        *value =
                            *value * y + helper_cosets[fi][idx] * product - sum_partial_products;

                        sum_helpers += helper_cosets[fi][idx];
                    }

                    // Accumulator constraint:
                    // (Z(ωX) - Z(X)- s·Σᵢhᵢ(X))·(t(X) + β) + m(X) = 0
                    *value = *value * y
                        + ((aggregator_coset[r_next]
                            - aggregator_coset[idx]
                            - selector * sum_helpers)
                            * table_value
                            + F::Ext::from(multiplicities_coset[idx]))
                            * l_active_row[idx];
                }

                // --- Trash constraints ---
                for (n, trash_poly) in trash_cosets.iter().enumerate() {
                    let flat = &self.trashcans_flat[n];
                    for (ri, rot) in flat.rotations.iter().enumerate() {
                        rot_indices[ri] = get_rotation_idx(idx, *rot, log_scale, log_n);
                    }
                    let compressed_expression = flat.evaluate::<F::Ext, B>(
                        &mut trash_bufs[n],
                        fixed,
                        advice,
                        instance,
                        &rot_indices,
                    );

                    let q = fixed[trash_selector_cols[n]][idx];
                    *value = *value * y + (compressed_expression - trash_poly[idx] * (F::ONE - q));
                }
            }
        });

        values
    }
}

impl<F: PrimeField> Default for GraphEvaluator<F> {
    fn default() -> Self {
        Self {
            // Fixed positions to allow easy access
            constants: vec![F::ZERO, F::ONE, F::from(2u64)],
            rotations: Vec::new(),
            calculations: Vec::new(),
            num_intermediates: 0,
        }
    }
}

impl<F: PrimeField> GraphEvaluator<F> {
    /// Adds a rotation
    fn add_rotation(&mut self, rotation: &Rotation) -> usize {
        let position = self.rotations.iter().position(|&c| c == rotation.0);
        match position {
            Some(pos) => pos,
            None => {
                self.rotations.push(rotation.0);
                self.rotations.len() - 1
            }
        }
    }

    /// Adds a constant
    fn add_constant(&mut self, constant: &F) -> ValueSource {
        let position = self.constants.iter().position(|&c| c == *constant);
        ValueSource::Constant(match position {
            Some(pos) => pos,
            None => {
                self.constants.push(*constant);
                self.constants.len() - 1
            }
        })
    }

    /// Adds a calculation.
    /// Currently does the simplest thing possible: just stores the
    /// resulting value so the result can be reused  when that calculation
    /// is done multiple times.
    fn add_calculation(&mut self, calculation: Calculation) -> ValueSource {
        let existing_calculation = self.calculations.iter().find(|c| c.calculation == calculation);
        match existing_calculation {
            Some(existing_calculation) => ValueSource::Intermediate(existing_calculation.target),
            None => {
                let target = self.num_intermediates;
                self.calculations.push(CalculationInfo {
                    calculation,
                    target,
                });
                self.num_intermediates += 1;
                ValueSource::Intermediate(target)
            }
        }
    }

    /// Generates an optimized evaluation for the expression
    fn add_expression(&mut self, expr: &Expression<F>) -> ValueSource {
        match expr {
            Expression::Constant(scalar) => self.add_constant(scalar),
            Expression::Selector(_selector) => unreachable!(),
            Expression::Fixed(query) => {
                let rot_idx = self.add_rotation(&query.rotation);
                self.add_calculation(Calculation::Store(ValueSource::Fixed(
                    query.column_index,
                    rot_idx,
                )))
            }
            Expression::Advice(query) => {
                let rot_idx = self.add_rotation(&query.rotation);
                self.add_calculation(Calculation::Store(ValueSource::Advice(
                    query.column_index,
                    rot_idx,
                )))
            }
            Expression::Instance(query) => {
                let rot_idx = self.add_rotation(&query.rotation);
                self.add_calculation(Calculation::Store(ValueSource::Instance(
                    query.column_index,
                    rot_idx,
                )))
            }
            Expression::Negated(a) => match **a {
                Expression::Constant(scalar) => self.add_constant(&-scalar),
                _ => {
                    let result_a = self.add_expression(a);
                    match result_a {
                        ValueSource::Constant(0) => result_a,
                        _ => self.add_calculation(Calculation::Negate(result_a)),
                    }
                }
            },
            Expression::Sum(a, b) => {
                // Undo subtraction stored as a + (-b) in expressions
                match &**b {
                    Expression::Negated(b_int) => {
                        let result_a = self.add_expression(a);
                        let result_b = self.add_expression(b_int);
                        if result_a == ValueSource::Constant(0) {
                            self.add_calculation(Calculation::Negate(result_b))
                        } else if result_b == ValueSource::Constant(0) {
                            result_a
                        } else {
                            self.add_calculation(Calculation::Sub(result_a, result_b))
                        }
                    }
                    _ => {
                        let result_a = self.add_expression(a);
                        let result_b = self.add_expression(b);
                        if result_a == ValueSource::Constant(0) {
                            result_b
                        } else if result_b == ValueSource::Constant(0) {
                            result_a
                        } else if result_a <= result_b {
                            self.add_calculation(Calculation::Add(result_a, result_b))
                        } else {
                            self.add_calculation(Calculation::Add(result_b, result_a))
                        }
                    }
                }
            }
            Expression::Product(a, b) => {
                let result_a = self.add_expression(a);
                let result_b = self.add_expression(b);
                if result_a == ValueSource::Constant(0) || result_b == ValueSource::Constant(0) {
                    ValueSource::Constant(0)
                } else if result_a == ValueSource::Constant(1) {
                    result_b
                } else if result_b == ValueSource::Constant(1) {
                    result_a
                } else if result_a == ValueSource::Constant(2) {
                    self.add_calculation(Calculation::Double(result_b))
                } else if result_b == ValueSource::Constant(2) {
                    self.add_calculation(Calculation::Double(result_a))
                } else if result_a == result_b {
                    self.add_calculation(Calculation::Square(result_a))
                } else if result_a <= result_b {
                    self.add_calculation(Calculation::Mul(result_a, result_b))
                } else {
                    self.add_calculation(Calculation::Mul(result_b, result_a))
                }
            }
            Expression::Scaled(a, f) => {
                if *f == F::ZERO {
                    ValueSource::Constant(0)
                } else if *f == F::ONE {
                    self.add_expression(a)
                } else {
                    let cst = self.add_constant(f);
                    let result_a = self.add_expression(a);
                    self.add_calculation(Calculation::Mul(result_a, cst))
                }
            }
        }
    }
}

/// Simple evaluation of an expression
pub fn evaluate<F: Field, B: PolynomialRepresentation>(
    expression: &Expression<F>,
    size: usize,
    log_scale: u32,
    fixed: &[Polynomial<F, B>],
    advice: &[Polynomial<F, B>],
    instance: &[Polynomial<F, B>],
) -> Vec<F> {
    let mut values = vec![F::ZERO; size];
    let log_n = size.ilog2();
    parallelize(&mut values, |values, start| {
        for (i, value) in values.iter_mut().enumerate() {
            let idx = start + i;
            *value = expression.evaluate(
                &|scalar| scalar,
                &|_| panic!("virtual selectors are removed during optimization"),
                &|query| {
                    fixed[query.column_index]
                        [get_rotation_idx(idx, query.rotation.0, log_scale, log_n)]
                },
                &|query| {
                    advice[query.column_index]
                        [get_rotation_idx(idx, query.rotation.0, log_scale, log_n)]
                },
                &|query| {
                    instance[query.column_index]
                        [get_rotation_idx(idx, query.rotation.0, log_scale, log_n)]
                },
                &|a| -a,
                &|a, b| a + b,
                &|a, b| a * b,
                &|a, scalar| a * scalar,
            );
        }
    });
    values
}

#[cfg(test)]
mod tests {
    use std::marker::PhantomData;

    use midnight_curves::Fq;
    use rand_chacha::ChaCha20Rng;
    use rand_core::SeedableRng;

    use super::*;
    use crate::{
        plonk::{AdviceQuery, FixedQuery, InstanceQuery},
        poly::{LagrangeCoeff, Polynomial, Rotation},
    };

    fn rand_poly<F: PrimeField>(rng: &mut ChaCha20Rng, n: usize) -> Polynomial<F, LagrangeCoeff> {
        Polynomial {
            values: (0..n).map(|_| F::random(&mut *rng)).collect(),
            _marker: PhantomData,
        }
    }

    // Note: We need this instead of Expression::evaluate to test for
    // Horner and Store as well.
    /// Reference evaluator for `GraphEvaluator` without flattening.
    #[allow(clippy::too_many_arguments)]
    fn ref_evaluate<F: PrimeField>(
        graph: &GraphEvaluator<F>,
        fixed: &[Polynomial<F, LagrangeCoeff>],
        advice: &[Polynomial<F, LagrangeCoeff>],
        instance: &[Polynomial<F, LagrangeCoeff>],
        rots: &[usize],
        beta: F,
        theta: F,
        tc: F,
    ) -> F {
        let mut im = vec![F::ZERO; graph.num_intermediates];
        let r = |vs: &ValueSource, im: &[F]| match *vs {
            ValueSource::Constant(i) => graph.constants[i],
            ValueSource::Intermediate(i) => im[i],
            ValueSource::Fixed(c, k) => fixed[c][rots[k]],
            ValueSource::Advice(c, k) => advice[c][rots[k]],
            ValueSource::Instance(c, k) => instance[c][rots[k]],
            ValueSource::Beta() => beta,
            ValueSource::Theta() => theta,
            ValueSource::TrashChallenge() => tc,
        };
        for ci in &graph.calculations {
            im[ci.target] = match &ci.calculation {
                Calculation::Add(a, b) => r(a, &im) + r(b, &im),
                Calculation::Sub(a, b) => r(a, &im) - r(b, &im),
                Calculation::Mul(a, b) => r(a, &im) * r(b, &im),
                Calculation::Square(v) => r(v, &im).square(),
                Calculation::Double(v) => r(v, &im).double(),
                Calculation::Negate(v) => -r(v, &im),
                Calculation::Store(v) => r(v, &im),
                Calculation::Horner(s, parts, f) => {
                    let fv = r(f, &im);
                    let mut acc = r(s, &im);
                    for p in parts {
                        acc = acc * fv + r(p, &im);
                    }
                    acc
                }
            };
        }
        *im.last().expect("non-empty graph")
    }

    /// Assert `FlatGraphEvaluator::evaluate` agrees with `ref_evaluate` for
    /// `graph`, and so does `FlatGraphEvaluator::evaluate_chunk` with the last
    /// value of `graph` as output, for several BATCH sizes, if `chunk`.
    fn check_graph<F: PrimeField>(graph: &GraphEvaluator<F>, n: usize, seed: u64, chunk: bool) {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);

        let log_n = n.trailing_zeros();
        // Log scaling factor for the extended domain. No extended domain log 1 = 0.
        let log_scale = 0u32;

        let fixed: Vec<_> = (0..3).map(|_| rand_poly(&mut rng, n)).collect();
        let advice: Vec<_> = (0..3).map(|_| rand_poly(&mut rng, n)).collect();
        let instance: Vec<_> = (0..2).map(|_| rand_poly(&mut rng, n)).collect();

        let prev: Vec<_> = (0..n).map(|_| F::random(&mut rng)).collect();

        let (beta, theta, tc, y) = (
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
        );

        let flat = graph.flatten();
        let rots = |idx: usize| -> Vec<usize> {
            graph
                .rotations
                .iter()
                .map(|&r| get_rotation_idx(idx, r, log_scale, log_n))
                .collect()
        };

        let expected: Vec<F> = (0..n)
            .map(|idx| {
                ref_evaluate(
                    graph,
                    &fixed,
                    &advice,
                    &instance,
                    &rots(idx),
                    beta,
                    theta,
                    tc,
                )
            })
            .collect();

        // Per-element `evaluate` check.
        // Checks negative (under 0) and positive (over n) wrap-around.
        for (idx, expected) in expected.iter().enumerate() {
            let mut buf = flat.new_values_buffer(&beta, &theta, &tc);
            let got =
                flat.evaluate::<F, LagrangeCoeff>(&mut buf, &fixed, &advice, &instance, &rots(idx));
            assert_eq!(*expected, got, "evaluate mismatch at idx={idx}");
        }
        if !chunk {
            return;
        }

        // `evaluate_chunk` parity across BATCH sizes and partial windows.
        let flat = flat.clone().compact(&[flat.result_idx]);
        let expected: Vec<F> = prev.iter().zip(&expected).map(|(p, e)| *p * y + e).collect();
        macro_rules! check_chunk {
            ($B:literal, $start:expr, $len:expr) => {{
                let mut out: Vec<F> = prev[$start..$start + $len].to_vec();
                flat.evaluate_chunk::<$B, F, LagrangeCoeff>(
                    &[F::ONE, y],
                    &mut out,
                    $start,
                    &fixed,
                    &advice,
                    &instance,
                    log_scale,
                    log_n,
                );
                assert_eq!(
                    &expected[$start..$start + $len],
                    out.as_slice(),
                    "BATCH={} start={} len={}",
                    $B,
                    $start,
                    $len
                );
            }};
        }
        check_chunk!(1, 0, n);
        check_chunk!(2, 0, n);
        check_chunk!(3, 0, n);
        check_chunk!(4, 0, n);
        check_chunk!(8, 0, n);
        check_chunk!(4, 1, n - 1);
        check_chunk!(4, 3, 5);
        check_chunk!(4, n - 1, 1);
    }

    /// `FlatGraphEvaluator` must agree with the original `GraphEvaluator`,
    /// both for a hand-built graph that uses every [`Calculation`] variant
    /// and for a graph built via `add_expression`.
    fn check_graphs<F: PrimeField>() {
        // Hand-built graph: every Calculation variant, all column types,
        // negative/positive rotations, and every named challenge slot if
        // `challenges`, or constants in their place.
        let hand_built = |challenges: bool| {
            let mut g = GraphEvaluator::<F>::default();
            let [beta, theta, tc] = match challenges {
                true => [
                    ValueSource::Beta(),
                    ValueSource::Theta(),
                    ValueSource::TrashChallenge(),
                ],
                false => [1, 2, 3].map(|c| g.add_constant(&F::from(c + 5))),
            };
            let (rm1, r0, r1, r2) = (
                g.add_rotation(&Rotation(-1)),
                g.add_rotation(&Rotation(0)),
                g.add_rotation(&Rotation(1)),
                g.add_rotation(&Rotation(2)),
            );

            // Fixed, advice and instance value sources.
            let f0 = g.add_calculation(Calculation::Store(ValueSource::Fixed(0, r0)));
            let f1 = g.add_calculation(Calculation::Store(ValueSource::Fixed(1, rm1)));
            let a0 = g.add_calculation(Calculation::Store(ValueSource::Advice(0, r1)));
            let a1 = g.add_calculation(Calculation::Store(ValueSource::Advice(1, r2)));
            let i0 = g.add_calculation(Calculation::Store(ValueSource::Instance(0, r0)));

            // Operations on all types of value sources.
            let add = g.add_calculation(Calculation::Add(f0, a0));
            let sub = g.add_calculation(Calculation::Sub(a1, i0));
            let mul = g.add_calculation(Calculation::Mul(add, sub));
            let sq = g.add_calculation(Calculation::Square(a0));
            let dbl = g.add_calculation(Calculation::Double(f1));
            let neg = g.add_calculation(Calculation::Negate(mul));
            let wb = g.add_calculation(Calculation::Mul(add, beta));
            let wt = g.add_calculation(Calculation::Add(wb, theta));
            let wc = g.add_calculation(Calculation::Sub(wt, tc));

            // Constant as a Calculation operand.
            let with_const = g.add_calculation(Calculation::Add(neg, ValueSource::Constant(2)));

            // Linear combination of the previous calculations by Horner.
            g.add_calculation(Calculation::Horner(
                ValueSource::Constant(1),
                vec![sq, dbl, neg, wc, with_const],
                wb,
            ));
            g
        };
        check_graph(&hand_built(true), 16, 0xCAFE, false);
        check_graph(&hand_built(false), 16, 0xCAFE, true);

        // Expression path: q * (a * b - c) + 7 * d.
        // Uses Sum / Product / Negated / Scaled simplifications inside
        // `add_expression`.
        let fixed_query = |col_idx, rot| {
            Expression::<F>::Fixed(FixedQuery {
                index: Some(col_idx),
                column_index: col_idx,
                rotation: Rotation(rot),
            })
        };
        let advice_query = |col_idx, rot| {
            Expression::<F>::Advice(AdviceQuery {
                index: Some(col_idx),
                column_index: col_idx,
                rotation: Rotation(rot),
            })
        };
        let instance_query = |col_idx, rot| {
            Expression::<F>::Instance(InstanceQuery {
                index: Some(col_idx),
                column_index: col_idx,
                rotation: Rotation(rot),
            })
        };

        let expr = fixed_query(0, 0)
            * (advice_query(0, 0) * advice_query(1, 1) - advice_query(2, -1))
            + Expression::Scaled(Box::new(instance_query(0, 0)), F::from(7u64));

        let mut g = GraphEvaluator::default();
        let _ = g.add_expression(&expr);
        check_graph(&g, 16, 0xBEEF, true);
    }

    #[test]
    fn flat_matches_graph() {
        check_graphs::<Fq>();
        #[cfg(feature = "dev-curves")]
        check_graphs::<midnight_curves::goldilocks::Goldilocks>();
    }
}
