//! IVC setup: circuit compilation and key generation.

use midnight_proofs::{
    plonk::{keygen_pk, keygen_vk_with_k},
    poly::commitment::PolynomialCommitmentScheme,
};

use super::{F, Ivc, IvcCircuit, IvcProver, IvcVerifier, PCS};

/// Sets up the IVC context: compiles the circuit of `2^k` rows, generates
/// keys, and initializes the prover at the genesis state.
///
/// Returns the stateful prover (set at genesis) and the verifier.
pub fn setup<T: Ivc, const LOG_BLOWUP: u32>(
    k: u32,
    ctx: T::Context,
) -> (IvcProver<T, LOG_BLOWUP>, IvcVerifier<T, LOG_BLOWUP>) {
    let params = <PCS<LOG_BLOWUP> as PolynomialCommitmentScheme<F>>::gen_params(k);
    let circuit = IvcCircuit::<T, LOG_BLOWUP>::new(k, ctx.clone());
    let vk = keygen_vk_with_k(&params, &circuit, k).expect("keygen_vk should not fail");
    let pk = keygen_pk(vk.clone(), &circuit).expect("keygen_pk should not fail");

    let verifier = IvcVerifier {
        ctx: ctx.clone(),
        vk,
    };
    let prover = IvcProver {
        params,
        circuit,
        pk,
        state: T::genesis(&ctx),
        proof: vec![],
    };
    (prover, verifier)
}
