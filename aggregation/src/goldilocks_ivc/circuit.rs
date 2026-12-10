//! The IVC circuit: given a previous state, a transition witness and a proof
//! that the previous state was itself valid, it verifies the prior proof and
//! applies the transition. The checks of the prior proof are discarded when the
//! previous state is genesis.

use midnight_circuits::{
    field::{
        NativeChip, NativeConfig, NativeGadget, RangeCheckChip, RangeCheckConfig,
        native::NB_EXTRA_ARITH_FIXED_COLS,
    },
    hash::poseidon_goldilocks::{PoseidonGoldilocksChip, PoseidonGoldilocksConfig},
    instructions::{AssignmentInstructions, BinaryInstructions},
    types::{ComposableChip, Instantiable},
    verifier::{
        AssignedVk, InCircuitTranscript, VerifierGadget,
        stir::{PoseidonGoldilocksTranscriptGadget, StirChips},
    },
};
use midnight_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Circuit, ConstraintSystem, Error, VerifyingKey},
};

use super::{AssignedNative, F, Ivc, IvcChips, PCS};

/// The number of advice columns of the arithmetic of the native gadget.
const NB_ARITH_COLS: usize = 5;

/// The bit length of the range-check table.
const RANGE_CHECK_BIT_LEN: usize = 8;

/// The public instance (statement) of an IVC proof: the current state.
#[derive(Clone, Debug)]
pub struct IvcInstance<T: Ivc> {
    pub(crate) state: T::State,
}

impl<T: Ivc> IvcInstance<T> {
    /// Returns the current state.
    pub fn state(&self) -> &T::State {
        &self.state
    }
}

/// The private witness for a single IVC step: the previous state, a proof of
/// its validity (if not genesis) and the transition witness.
#[derive(Clone, Debug)]
pub struct IvcWitness<T: Ivc> {
    pub(crate) prev_state: T::State,
    pub(crate) prev_proof: Vec<u8>,
    pub(crate) transition_witness: T::Witness,
}

/// The configuration of [`IvcCircuit`].
#[derive(Clone, Debug)]
pub struct IvcConfig {
    native: NativeConfig,
    /// The native chip of the second coordinate of the extension.
    native_1: NativeConfig,
    range_check: RangeCheckConfig<F>,
    poseidon: PoseidonGoldilocksConfig,
}

/// The IVC circuit, parameterized by a transition function `T`.
///
/// For an instance `(vk, state)`, where `vk` is the verifying key of the IVC
/// circuit itself, it proves knowledge of an [`IvcWitness`]
/// `(prev_state, prev_proof, transition_witness)` such that:
///
/// 1. `state` is the result of applying the transition function to `prev_state`
///    with `transition_witness`,
/// 2. `prev_state` is genesis OR `prev_proof` is a valid proof (under `vk`) for
///    the instance `(vk, prev_state)`.
#[derive(Clone, Debug)]
pub struct IvcCircuit<T: Ivc, const LOG_BLOWUP: u32> {
    k: u32,
    cs: ConstraintSystem<F>,
    ctx: T::Context,
    vk: Value<VerifyingKey<F, PCS<LOG_BLOWUP>>>,
    witness: Value<IvcWitness<T>>,
}

impl<T: Ivc, const LOG_BLOWUP: u32> IvcCircuit<T, LOG_BLOWUP> {
    /// The IVC circuit of `2^k` rows, without witnesses.
    pub fn new(k: u32, ctx: T::Context) -> Self {
        let mut cs = ConstraintSystem::with_extension();
        Self::configure(&mut cs);
        IvcCircuit {
            k,
            cs: cs.into_finalized(),
            ctx,
            vk: Value::unknown(),
            witness: Value::unknown(),
        }
    }

    /// Returns a reference to the context.
    pub fn ctx(&self) -> &T::Context {
        &self.ctx
    }

    /// The circuit of the step proving `witness`, under `vk`.
    pub(crate) fn with_witness(
        &self,
        vk: &VerifyingKey<F, PCS<LOG_BLOWUP>>,
        witness: IvcWitness<T>,
    ) -> Self {
        IvcCircuit {
            vk: Value::known(vk.clone()),
            witness: Value::known(witness),
            ..self.clone()
        }
    }

    /// The public inputs of the instance `(vk, state)`.
    pub fn format_instance(vk: &VerifyingKey<F, PCS<LOG_BLOWUP>>, state: &T::State) -> Vec<F> {
        [
            AssignedVk::<F, PCS<LOG_BLOWUP>>::as_public_input(vk),
            T::format_public_input(state),
        ]
        .concat()
    }
}

impl<T: Ivc, const LOG_BLOWUP: u32> Circuit<F> for IvcCircuit<T, LOG_BLOWUP> {
    type Config = IvcConfig;
    type FloorPlanner = SimpleFloorPlanner;
    type Params = ();

    fn without_witnesses(&self) -> Self {
        IvcCircuit {
            vk: Value::unknown(),
            witness: Value::unknown(),
            ..self.clone()
        }
    }

    fn configure(meta: &mut ConstraintSystem<F>) -> IvcConfig {
        let advice: [_; NB_ARITH_COLS] = core::array::from_fn(|_| meta.advice_column());
        advice.iter().for_each(|c| meta.enable_equality(*c));
        let fixed: [_; NB_ARITH_COLS + NB_EXTRA_ARITH_FIXED_COLS] =
            core::array::from_fn(|_| meta.fixed_column());
        let instances = [meta.instance_column(), meta.instance_column()];
        let poseidon_advice = core::array::from_fn(|_| meta.advice_column());
        let advice_1: [_; NB_ARITH_COLS] = core::array::from_fn(|_| meta.advice_column());
        advice_1.iter().for_each(|c| meta.enable_equality(*c));
        let fixed_1: [_; NB_ARITH_COLS + NB_EXTRA_ARITH_FIXED_COLS] =
            core::array::from_fn(|_| meta.fixed_column());
        IvcConfig {
            native: NativeChip::configure(meta, &(advice.to_vec(), fixed.to_vec(), instances)),
            native_1: NativeChip::configure(
                meta,
                &(advice_1.to_vec(), fixed_1.to_vec(), instances),
            ),
            range_check: RangeCheckChip::configure(
                meta,
                &(advice.to_vec(), fixed[..4].to_vec(), RANGE_CHECK_BIT_LEN),
            ),
            poseidon: PoseidonGoldilocksChip::configure(meta, poseidon_advice),
        }
    }

    fn synthesize(&self, config: IvcConfig, mut layouter: impl Layouter<F>) -> Result<(), Error> {
        let l = &mut layouter;
        let native_chip = NativeChip::new(&config.native, &());
        let range_check = RangeCheckChip::new(&config.range_check, &native_chip);
        let native = NativeGadget::new(native_chip, range_check.clone());
        let poseidon = PoseidonGoldilocksChip::new(config.poseidon);
        let ivc = T::new(
            IvcChips {
                native: native.clone(),
                poseidon: poseidon.clone(),
            },
            &self.ctx,
        );

        let native_1 =
            NativeGadget::new(NativeChip::new(&config.native_1, &()), range_check.clone());
        let stir_chips = StirChips::new(&native, &poseidon, self.k)
            .with_coordinate_natives(vec![native.clone(), native_1]);
        let verifier = VerifierGadget::<F, PCS<LOG_BLOWUP>>::new(&stir_chips, &native)
            .with_ext_chip(stir_chips.ext().clone());
        let self_vk = verifier.assign_vk_as_public_input(l, self.vk.as_ref(), &self.cs)?;

        let witness = self.witness.as_ref();
        let prev_state = ivc.assign(l, witness.map(|w| w.prev_state.clone()))?;
        let next_state = ivc.circuit_transition(
            l,
            &prev_state,
            witness.map(|w| w.transition_witness.clone()),
        )?;
        ivc.constrain_as_public_input(l, &next_state)?;

        // Verify a witnessed proof that ensures the validity of `prev_state`.
        let prev_proof_pi = [
            midnight_circuits::instructions::PublicInputInstructions::as_public_input(
                &verifier, l, &self_vk,
            )?,
            ivc.as_public_input(l, &prev_state)?,
        ]
        .concat();
        let mut transcript = PoseidonGoldilocksTranscriptGadget::new(&poseidon, &native);
        transcript.init_with_proof(l, witness.map(|w| w.prev_proof.clone()))?;
        let guard = verifier.prepare(l, &self_vk, &[], &[&[], &prev_proof_pi], &mut transcript)?;

        // If `prev_state` is genesis, the checks of the proof are discarded.
        let is_genesis = ivc.circuit_is_genesis(&native, l, &self.ctx, &prev_state)?;
        let is_not_genesis: AssignedNative<F> = native.not(l, &is_genesis)?.into();
        let zero: AssignedNative<F> = native.assign_fixed(l, F::from(0))?;
        let triples: Vec<_> = (guard.checks(&zero).into_iter())
            .map(|(a, b)| (is_not_genesis.clone(), a, b))
            .collect();
        poseidon.assert_zero_products(l, &triples)?;

        range_check.load(l)
    }
}
