use std::{collections::BTreeMap, marker::PhantomData, ops::Range};

use ff::PrimeField;
use midnight_curves::ff_ext::{ExtensionField, WithExtension};
use rayon::iter::{
    IndexedParallelIterator, IntoParallelIterator, IntoParallelRefIterator, ParallelIterator,
};

use crate::{
    plonk::{
        AbsorbedVk, ConstraintSystem, Error,
        argument::{self, Evaluation},
    },
    poly::{
        Coeff, ExtendedLagrangeCoeff, FftDomain, Polynomial, PolynomialLabel,
        PolynomialRepresentation, ProverQuery, Rotation, commitment::PolynomialCommitmentScheme,
    },
    transcript::{Hashable, Transcript},
    utils::arithmetic::eval_polynomial_seq,
};

#[derive(Debug)]
pub(crate) struct Committed<F: PrimeField, B: PolynomialRepresentation> {
    labels: Vec<PolynomialLabel>,
    polys: Vec<Polynomial<F, B>>,
}

impl<F: PrimeField, B: PolynomialRepresentation> Committed<F, B> {
    fn from_map(polys_map: BTreeMap<PolynomialLabel, Polynomial<F, B>>) -> Self {
        let (labels, polys) = polys_map.into_iter().unzip();
        Committed { labels, polys }
    }

    /// The polynomial the group holds under `label`, if any.
    pub(crate) fn poly(&self, label: &PolynomialLabel) -> Option<&Polynomial<F, B>> {
        self.labels.binary_search(label).ok().map(|i| &self.polys[i])
    }

    /// The polynomials the group holds under `labels`, as a slice in the same
    /// order.
    ///
    /// # Panics
    ///
    /// Panics if `labels` is not a run of consecutive labels of the group, in
    /// their `Ord` order.
    pub(crate) fn polys_of(&self, labels: &[PolynomialLabel]) -> &[Polynomial<F, B>] {
        &self.polys[self.range_of(labels)]
    }

    /// The positions in the group of the polynomials under `labels`, as in
    /// [`Self::polys_of`].
    fn range_of(&self, labels: &[PolynomialLabel]) -> Range<usize> {
        let start = match labels.first() {
            Some(first) => self.labels.binary_search(first).unwrap_or(self.labels.len()),
            None => 0,
        };
        let end = start + labels.len();
        assert!(
            end <= self.labels.len() && self.labels[start..end] == *labels,
            "the labels are not a run of consecutive labels of the group"
        );
        start..end
    }
}

impl<F: WithExtension> Committed<F, Coeff> {
    /// The polynomials of [`Self::polys_of`] on the extended coset, taken from
    /// the commitment if `PCS` kept them.
    pub(crate) fn extended_of<PCS: PolynomialCommitmentScheme<F>>(
        &self,
        fft_domain: &FftDomain<F>,
        labels: &[PolynomialLabel],
    ) -> Vec<Polynomial<F, ExtendedLagrangeCoeff>> {
        let range = self.range_of(labels);
        PCS::extended_evaluations(fft_domain.domain(), &self.polys, range.clone()).unwrap_or_else(
            || {
                self.polys[range]
                    .par_iter()
                    .map(|p| fft_domain.coeff_to_extended(p.clone()))
                    .collect()
            },
        )
    }
}

impl<F: PrimeField, B: PolynomialRepresentation> Committed<F, B> {
    pub fn into_coeff(self, fft_domain: &FftDomain<F>) -> Committed<F, Coeff> {
        Committed {
            labels: self.labels,
            polys: self.polys.into_par_iter().map(|p| B::self_to_coeff(fft_domain, p)).collect(),
        }
    }
}

impl<F: WithExtension, B: PolynomialRepresentation> Committed<F, B> {
    /// Commits to the polynomials of `polys_map` in the representation given by
    /// `encode`. The group keeps them as given.
    pub fn commit<PCS, T, E>(
        params: &PCS::Parameters,
        polys_map: BTreeMap<PolynomialLabel, Polynomial<F, B>>,
        encode: impl Fn(&Polynomial<F, B>) -> Polynomial<F, E> + Send + Sync,
        transcript: &mut T,
    ) -> Result<Self, Error>
    where
        PCS: PolynomialCommitmentScheme<F>,
        PCS::Commitment: Hashable<T::Hash>,
        T: Transcript,
        E: PolynomialRepresentation,
    {
        let group = Self::from_map(polys_map);
        let encoded: Vec<_> = group.polys.par_iter().map(encode).collect();
        let commitment =
            PCS::commit_many(params, &encoded.iter().collect::<Vec<_>>(), &group.labels);

        PCS::write_commitment(transcript, &commitment)?;

        Ok(group)
    }
}

/// A group whose polynomials are committed to in the verifying key rather than
/// in the proof. It takes part in a proof, as a [`Committed`], only once that
/// verifying key has been absorbed into the transcript; see
/// [`Self::committed`].
#[derive(Debug)]
pub(crate) struct KeyGroup<F: PrimeField> {
    committed: Committed<F, Coeff>,
    /// The `transcript_repr` of the verifying key holding the group's
    /// commitment.
    vk_repr: F,
}

impl<F: WithExtension> KeyGroup<F> {
    /// The group of `polys_map`, whose commitment is held by the verifying key
    /// of `transcript_repr` `vk_repr`.
    pub(crate) fn new(
        polys_map: BTreeMap<PolynomialLabel, Polynomial<F, Coeff>>,
        vk_repr: F,
    ) -> Self {
        KeyGroup {
            committed: Committed::from_map(polys_map),
            vk_repr,
        }
    }

    /// The group as a [`Committed`], given the witness that the verifying key
    /// holding its commitment has been absorbed.
    ///
    /// # Panics
    ///
    /// Panics if `vk` is the witness of a different verifying key.
    pub(crate) fn committed<PCS: PolynomialCommitmentScheme<F>>(
        &self,
        vk: &AbsorbedVk<'_, F, PCS>,
    ) -> &Committed<F, Coeff> {
        assert!(
            vk.transcript_repr() == self.vk_repr,
            "the absorbed verifying key does not hold the commitment to this group"
        );
        &self.committed
    }
}

pub(crate) struct Evaluated<'a, F: WithExtension> {
    committed: &'a Committed<F, Coeff>,
    pub(crate) evals_map: BTreeMap<PolynomialLabel, Vec<Evaluation<F::Ext>>>,
}

impl<F: WithExtension> Committed<F, Coeff> {
    /// Evaluates every polynomial of the group at each of its evaluation
    /// points and writes the evaluations to the proof, in the labels' `Ord`
    /// order.
    ///
    /// Borrows the group rather than consuming it.
    pub(crate) fn evaluate<T>(
        &self,
        cs: &ConstraintSystem<F>,
        x_rotations: &BTreeMap<Rotation, F::Ext>,
        transcript: &mut T,
    ) -> Result<Evaluated<'_, F>, Error>
    where
        F::Ext: Hashable<T::Hash>,
        T: Transcript,
    {
        let evaluate = |poly: &Polynomial<F, Coeff>, x: F::Ext| -> Evaluation<F::Ext> {
            Evaluation {
                point: x,
                eval: eval_polynomial_seq(poly, x),
            }
        };

        let evals_map: BTreeMap<PolynomialLabel, Vec<Evaluation<F::Ext>>> = self
            .labels
            .par_iter()
            .zip(self.polys.par_iter())
            .map(|(label, poly)| {
                let eval_points = argument::eval_points(cs, label, x_rotations);
                (
                    label.clone(),
                    eval_points.into_iter().map(|point| evaluate(poly, point)).collect(),
                )
            })
            .collect();

        for evals in evals_map.values() {
            for evaluation in evals.iter() {
                transcript.write(&evaluation.eval)?;
            }
        }

        Ok(Evaluated {
            committed: self,
            evals_map,
        })
    }
}

impl<F: WithExtension> Evaluated<'_, F> {
    /// Adds the evaluation `eval` at `point` of the group's polynomial `label`,
    /// one the verifier derives rather than reads from the proof.
    pub(crate) fn insert(&mut self, label: PolynomialLabel, point: F::Ext, eval: F::Ext) {
        self.evals_map.insert(label, vec![Evaluation { point, eval }]);
    }

    pub(crate) fn open(&self) -> impl Iterator<Item = ProverQuery<'_, F>> + Clone {
        self.evals_map.iter().flat_map(|(label, evaluations)| {
            evaluations.iter().map(|evaluation| {
                ProverQuery::new(
                    &self.committed.labels,
                    &self.committed.polys,
                    evaluation.point,
                    label.clone(),
                )
            })
        })
    }
}

/// The base-field coordinates of `poly`, in the order of
/// [`argument::coordinates`].
pub(crate) fn split<F: WithExtension, B: Sync>(
    poly: &Polynomial<F::Ext, B>,
) -> Vec<Polynomial<F, B>> {
    (0..F::Ext::DEGREE)
        .map(|i| Polynomial {
            values: poly.values.par_iter().map(|v| v.coord(i)).collect(),
            _marker: PhantomData,
        })
        .collect()
}

/// The `F::Ext`-valued polynomial of base-field coordinates `coords`, in the
/// order of [`argument::coordinates`].
pub(crate) fn join<F: WithExtension, B: Sync>(
    coords: &[Polynomial<F, B>],
) -> Polynomial<F::Ext, B> {
    let basis: Vec<F::Ext> = (0..coords.len()).map(argument::basis::<F>).collect();
    Polynomial {
        values: (0..coords[0].len())
            .into_par_iter()
            .map(|j| {
                // The first element of the basis is 1.
                (coords[1..].iter().zip(&basis[1..]))
                    .fold(F::Ext::from(coords[0][j]), |acc, (c, e)| acc + *e * c[j])
            })
            .collect(),
        _marker: PhantomData,
    }
}
