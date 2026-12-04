use crate::verifier::{InCircuitPCS, VerifierField};

/// In-circuit verifier trace of a proof.
#[derive(Debug)]
pub struct VerifierTrace<F: VerifierField, PCS: InCircuitPCS<F>> {
    pub(crate) phase0_committed: super::argument::Committed<F, PCS>,
    pub(crate) phase1_committed: super::argument::Committed<F, PCS>,
    pub(crate) phase2_committed: super::argument::Committed<F, PCS>,
    pub(crate) beta: F::AssignedExt,
    pub(crate) gamma: F::AssignedExt,
    pub(crate) theta: F::AssignedExt,
    pub(crate) trash_challenge: F::AssignedExt,
    pub(crate) y: F::AssignedExt,
}
