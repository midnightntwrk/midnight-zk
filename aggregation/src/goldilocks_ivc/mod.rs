//! Incrementally Verifiable Computation (IVC) over Goldilocks.
//!
//! The counterpart of [`ivc`](crate::ivc) without curve-based cryptography:
//! the proofs are committed with [`StirPCS`] and their transcript is hashed
//! with [`PoseidonGoldilocks`], so that the IVC circuit can verify the proof
//! of the previous step in full. There is no accumulator: the checks of the
//! previous proof are values that must be zero, all of which the circuit
//! discards when the previous state is genesis.
//!
//! `LOG_BLOWUP` is the log of the inverse of the rate of [`StirPCS`].

pub use circuit::{IvcCircuit, IvcInstance, IvcWitness};
use midnight_circuits::{
    field::NativeGadget,
    hash::poseidon_goldilocks::PoseidonGoldilocksChip,
    instructions::{BinaryInstructions, EqualityInstructions},
    types::{AssignedBit, AssignedNative},
};
use midnight_proofs::{
    circuit::{Layouter, Value},
    plonk::Error,
    poly::stir::StirPCS,
    transcript::PoseidonGoldilocks,
};
pub use prover::IvcProver;
pub use setup::setup;
pub use verifier::IvcVerifier;

pub use crate::ivc::IvcError;

/// The field of the IVC circuit.
pub type F = midnight_curves::goldilocks::Goldilocks;

/// The commitment scheme of the IVC proofs, which the IVC circuit also
/// verifies in-circuit.
pub type PCS<const LOG_BLOWUP: u32> = StirPCS<LOG_BLOWUP, 4, 20, PoseidonGoldilocks>;

pub mod circuit;
pub mod prover;
pub mod setup;
pub mod verifier;

/// The chips of the IVC circuit, available to the transition function.
#[derive(Clone, Debug)]
pub struct IvcChips {
    /// Native arithmetic.
    pub native: NativeGadget<F>,
    /// The Poseidon permutation.
    pub poseidon: PoseidonGoldilocksChip,
}

/// External configuration for an IVC computation, see
/// [`ivc::IvcContext`](crate::ivc::IvcContext).
pub trait IvcContext: Clone {
    /// The external configuration threaded through the IVC framework.
    type Context: Clone + std::fmt::Debug;

    /// Constructs the in-circuit gadget from the chips of the IVC circuit and
    /// the provided context.
    fn new(chips: IvcChips, ctx: &Self::Context) -> Self;
}

/// State representation for an IVC computation, see
/// [`ivc::IvcState`](crate::ivc::IvcState).
pub trait IvcState: IvcContext {
    /// The native (off-circuit) state type.
    type State: Clone + std::fmt::Debug;

    /// The constant-size in-circuit state type.
    type AssignedState: Clone;

    /// The genesis (initial) state of the IVC chain.
    fn genesis(ctx: &Self::Context) -> Self::State;

    /// Off-circuit check that the state meets the required invariants,
    /// automatically called by [`IvcVerifier::verify`].
    fn decider(ctx: &Self::Context, state: &Self::State) -> bool;
}

/// Input/output interface for IVC state values, see
/// [`ivc::IvcIO`](crate::ivc::IvcIO).
pub trait IvcIO: IvcState {
    /// Assigns a [`State`](IvcState::State) value as a private input.
    fn assign(
        &self,
        layouter: &mut impl Layouter<F>,
        value: Value<Self::State>,
    ) -> Result<Self::AssignedState, Error>;

    /// Constrains the assigned state as a public input to the circuit.
    fn constrain_as_public_input(
        &self,
        layouter: &mut impl Layouter<F>,
        state: &Self::AssignedState,
    ) -> Result<(), Error>;

    /// Returns the cells of the assigned state formatted as public input,
    /// which must be computationally binding.
    fn as_public_input(
        &self,
        layouter: &mut impl Layouter<F>,
        state: &Self::AssignedState,
    ) -> Result<Vec<AssignedNative<F>>, Error>;

    /// Formats a [`State`](IvcState::State) as raw native field elements
    /// (off-circuit analog of [`as_public_input`](Self::as_public_input)).
    fn format_public_input(state: &Self::State) -> Vec<F>;
}

/// A single-step transition function for an IVC computation, see
/// [`ivc::IvcTransition`](crate::ivc::IvcTransition).
pub trait IvcTransition: IvcState {
    /// The witness type for a single transition step.
    type Witness: Clone + std::fmt::Debug;

    /// Computes the next state from the current state and witness
    /// (off-circuit).
    fn transition(ctx: &Self::Context, state: &Self::State, witness: Self::Witness) -> Self::State;

    /// Computes the next state in-circuit from the current state and witness.
    fn circuit_transition(
        &self,
        layouter: &mut impl Layouter<F>,
        state: &Self::AssignedState,
        witness: Value<Self::Witness>,
    ) -> Result<Self::AssignedState, Error>;
}

/// Convenience trait combining [`IvcTransition`] and [`IvcIO`], with the
/// genesis-detection helpers of [`ivc::Ivc`](crate::ivc::Ivc).
pub trait Ivc: IvcTransition + IvcIO {
    /// Off-circuit genesis check: returns `true` if `state` is genesis.
    fn is_genesis(ctx: &Self::Context, state: &Self::State) -> bool {
        Self::format_public_input(state) == Self::format_public_input(&Self::genesis(ctx))
    }

    /// In-circuit genesis check: returns a bit that is `true` iff the state
    /// represented by the given `AssignedState` is genesis.
    fn circuit_is_genesis(
        &self,
        native: &NativeGadget<F>,
        layouter: &mut impl Layouter<F>,
        ctx: &Self::Context,
        state: &Self::AssignedState,
    ) -> Result<AssignedBit<F>, Error> {
        let pi = self.as_public_input(layouter, state)?;
        let genesis_pi = Self::format_public_input(&Self::genesis(ctx));
        assert_eq!(pi.len(), genesis_pi.len());
        let bits = (pi.iter().zip(genesis_pi))
            .map(|(x, c)| native.is_equal_to_fixed(layouter, x, c))
            .collect::<Result<Vec<_>, _>>()?;
        native.and(layouter, &bits)
    }
}

impl<I: IvcTransition + IvcIO> Ivc for I {}
