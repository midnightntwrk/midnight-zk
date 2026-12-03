//! Representation of a Trace for a single proof being generated.

use midnight_curves::ff_ext::WithExtension;

use crate::{
    plonk::argument,
    poly::{Coeff, LagrangeCoeff, Polynomial, commitment::PolynomialCommitmentScheme},
};

/// Prover's trace of a proof.
#[derive(Debug)]
pub struct ProverTrace<'a, F: WithExtension> {
    pub(crate) instance_polys: Vec<Polynomial<F, Coeff>>,
    #[allow(dead_code)]
    // This field will be useful for split accumulation
    pub(crate) instance_values: Vec<Polynomial<F, LagrangeCoeff>>,
    pub(crate) phase0_committed: &'a argument::prover::Committed<F, Coeff>,
    pub(crate) phase1_committed: argument::prover::Committed<F, Coeff>,
    pub(crate) phase2_committed: argument::prover::Committed<F, Coeff>,
    pub(crate) beta: F::Ext,
    pub(crate) gamma: F::Ext,
    pub(crate) theta: F::Ext,
    pub(crate) trash_challenge: F::Ext,
    pub(crate) y: F::Ext,
}

/// Verifier's trace of a proof.
#[derive(Debug)]
pub struct VerifierTrace<F: WithExtension, PCS: PolynomialCommitmentScheme<F>> {
    pub(crate) phase0_committed: argument::verifier::Committed<F, PCS>,
    pub(crate) phase1_committed: argument::verifier::Committed<F, PCS>,
    pub(crate) phase2_committed: argument::verifier::Committed<F, PCS>,
    pub(crate) beta: F::Ext,
    pub(crate) gamma: F::Ext,
    pub(crate) theta: F::Ext,
    pub(crate) trash_challenge: F::Ext,
    pub(crate) y: F::Ext,
}
