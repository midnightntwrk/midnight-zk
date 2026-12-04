//! IVC verifier.

use midnight_proofs::{
    plonk::{VerifyingKey, prepare},
    poly::commitment::Guard,
    transcript::{CircuitTranscript, PoseidonGoldilocks, Transcript},
};

use super::{F, Ivc, IvcCircuit, IvcError, IvcInstance, PCS};

/// The verifier of IVC proofs, holding the verifying key of the IVC circuit.
#[derive(Clone, Debug)]
pub struct IvcVerifier<T: Ivc, const LOG_BLOWUP: u32> {
    pub(crate) ctx: T::Context,
    pub(crate) vk: VerifyingKey<F, PCS<LOG_BLOWUP>>,
}

impl<T: Ivc, const LOG_BLOWUP: u32> IvcVerifier<T, LOG_BLOWUP> {
    /// The canonical verifying key of the IVC circuit.
    pub fn vk(&self) -> &VerifyingKey<F, PCS<LOG_BLOWUP>> {
        &self.vk
    }

    /// Verifies an IVC proof against the given instance, and runs the
    /// application-level [`decider`](super::IvcState::decider) on its state.
    pub fn verify(&self, instance: &IvcInstance<T>, proof: &[u8]) -> Result<(), IvcError> {
        if !T::decider(&self.ctx, &instance.state) {
            return Err(IvcError::DeciderFailed);
        }
        let pi = IvcCircuit::<T, LOG_BLOWUP>::format_instance(&self.vk, &instance.state);
        let mut transcript = CircuitTranscript::<PoseidonGoldilocks>::init_from_bytes(proof);
        let guard = prepare::<F, PCS<LOG_BLOWUP>, _>(&self.vk, &[], &[&[], &pi], &mut transcript)
            .map_err(|_| IvcError::InvalidProof)?;
        transcript.assert_empty().map_err(|_| IvcError::TranscriptNotEmpty)?;
        guard.verify(&()).map_err(|_| IvcError::InvalidProof)
    }
}
