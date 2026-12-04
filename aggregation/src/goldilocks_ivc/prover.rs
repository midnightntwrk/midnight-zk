//! Stateful IVC prover.
//!
//! Each call to [`IvcProver::prove_step`] advances the chain by one
//! transition: it verifies the previous proof off-circuit, produces a proof
//! for the updated state, and stores it so the next step can build on it.

use midnight_proofs::{
    plonk::{ProvingKey, create_proof, prepare},
    poly::commitment::{Guard, PolynomialCommitmentScheme},
    transcript::{CircuitTranscript, PoseidonGoldilocks, Transcript},
};
use rand::rngs::OsRng;

use super::{F, Ivc, IvcCircuit, IvcError, IvcInstance, IvcWitness, PCS};

/// Stateful IVC prover holding the parameters, the proving key and the
/// current state with its proof.
///
/// Created via [`super::setup()`].
#[derive(Debug)]
pub struct IvcProver<T: Ivc, const LOG_BLOWUP: u32> {
    pub(crate) params: <PCS<LOG_BLOWUP> as PolynomialCommitmentScheme<F>>::Parameters,
    pub(crate) circuit: IvcCircuit<T, LOG_BLOWUP>,
    pub(crate) pk: ProvingKey<F, PCS<LOG_BLOWUP>>,
    pub(crate) state: T::State,
    pub(crate) proof: Vec<u8>,
}

impl<T: Ivc, const LOG_BLOWUP: u32> IvcProver<T, LOG_BLOWUP> {
    /// Resets the prover to a previously saved state and its proof.
    pub fn resume_from(&mut self, state: T::State, proof: Vec<u8>) {
        self.state = state;
        self.proof = proof;
    }

    /// Creates an IVC proof for a single transition step, from the current
    /// state and the given witness, and updates the internal state.
    pub fn prove_step(&mut self, transition_witness: T::Witness) -> Result<Vec<u8>, IvcError> {
        let ctx = self.circuit.ctx();
        let next_state = T::transition(ctx, &self.state, transition_witness.clone());
        let vk = self.pk.get_vk();

        // Off-circuit verification of the previous proof.
        if !T::is_genesis(ctx, &self.state) {
            let prev_pi = IvcCircuit::<T, LOG_BLOWUP>::format_instance(vk, &self.state);
            let mut transcript =
                CircuitTranscript::<PoseidonGoldilocks>::init_from_bytes(&self.proof);
            let guard =
                prepare::<F, PCS<LOG_BLOWUP>, _>(vk, &[], &[&[], &prev_pi], &mut transcript)?;
            guard.verify(&()).map_err(|_| IvcError::InvalidProof)?;
        }

        let witness = IvcWitness {
            prev_state: self.state.clone(),
            prev_proof: self.proof.clone(),
            transition_witness,
        };
        let circuit = self.circuit.with_witness(vk, witness);
        let pi = IvcCircuit::<T, LOG_BLOWUP>::format_instance(vk, &next_state);
        let mut transcript = CircuitTranscript::<PoseidonGoldilocks>::init();
        create_proof::<F, PCS<LOG_BLOWUP>, _, _>(
            &self.params,
            &self.pk,
            &circuit,
            0,
            &[&[], &pi],
            &mut transcript,
            OsRng,
        )?;
        let proof = transcript.finalize();

        self.state = next_state;
        self.proof = proof.clone();
        Ok(proof)
    }

    /// Returns the public instance corresponding to the current IVC state.
    pub fn instance(&self) -> IvcInstance<T> {
        IvcInstance {
            state: self.state.clone(),
        }
    }
}
