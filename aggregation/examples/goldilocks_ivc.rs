//! Incrementally Verifiable Computation (IVC) over Goldilocks, with proofs
//! committed with STIR at rates 1/8 and 1/16.
//!
//! The transition function iteratively hashes a value with the Poseidon
//! permutation over Goldilocks, as the [`ivc`](../ivc.rs) example does over
//! BLS12-381.
//!
//! DO NOT add this example to the CI as it is slow.

use std::time::Instant;

use ff::Field;
use midnight_aggregation::goldilocks_ivc::{
    self, F, IvcChips, IvcCircuit, IvcContext, IvcIO, IvcState, IvcTransition, PCS,
};
use midnight_circuits::{
    hash::poseidon_goldilocks::{AssignedDigest, WIDTH, permutation},
    instructions::*,
    types::AssignedNative,
};
use midnight_proofs::{
    circuit::{Layouter, Value},
    dev::cost_model::circuit_model,
    plonk::Error,
};

/// IVC state: a counter and a hash-chain value.
///
/// A valid IVC state is such that `val` is the result of applying `cnt` rounds
/// of Poseidon to the genesis value of 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    cnt: F,
    val: [F; 4],
}

/// In-circuit counterpart of [`State`].
#[derive(Clone, Debug)]
pub struct AssignedState {
    cnt: AssignedNative<F>,
    val: AssignedDigest,
}

/// IVC transition that applies N rounds of Poseidon hashing to the value, and
/// increments the counter by N. A round compresses the value with zero.
#[derive(Clone, Debug)]
pub struct PoseidonChain<const N: usize> {
    chips: IvcChips,
}

impl<const N: usize> IvcContext for PoseidonChain<N> {
    type Context = ();

    fn new(chips: IvcChips, _ctx: &()) -> Self {
        PoseidonChain { chips }
    }
}

impl<const N: usize> IvcState for PoseidonChain<N> {
    type State = State;
    type AssignedState = AssignedState;

    fn genesis(_ctx: &()) -> State {
        State {
            cnt: F::ZERO,
            val: [F::ZERO; 4],
        }
    }

    fn decider(_ctx: &(), _state: &State) -> bool {
        true
    }
}

impl<const N: usize> IvcIO for PoseidonChain<N> {
    fn assign(
        &self,
        layouter: &mut impl Layouter<F>,
        value: Value<State>,
    ) -> Result<AssignedState, Error> {
        let native = &self.chips.native;
        let val = value.map(|s| s.val).transpose_array();
        Ok(AssignedState {
            cnt: native.assign(layouter, value.map(|s| s.cnt))?,
            val: native.assign_many(layouter, &val)?.try_into().unwrap(),
        })
    }

    fn constrain_as_public_input(
        &self,
        layouter: &mut impl Layouter<F>,
        state: &AssignedState,
    ) -> Result<(), Error> {
        let native = &self.chips.native;
        native.constrain_as_public_input(layouter, &state.cnt)?;
        (state.val.iter()).try_for_each(|v| native.constrain_as_public_input(layouter, v))
    }

    fn as_public_input(
        &self,
        _layouter: &mut impl Layouter<F>,
        state: &AssignedState,
    ) -> Result<Vec<AssignedNative<F>>, Error> {
        Ok([vec![state.cnt.clone()], state.val.to_vec()].concat())
    }

    fn format_public_input(state: &State) -> Vec<F> {
        [vec![state.cnt], state.val.to_vec()].concat()
    }
}

impl<const N: usize> IvcTransition for PoseidonChain<N> {
    // This transition function is deterministic, it does not depend on a witness.
    type Witness = ();

    fn transition(_ctx: &(), state: &State, _witness: ()) -> State {
        let mut val = state.val;
        for _ in 0..N {
            let mut input = [F::ZERO; WIDTH];
            input[..4].copy_from_slice(&val);
            val = permutation(input)[..4].try_into().unwrap();
        }
        State {
            cnt: state.cnt + F::from(N as u64),
            val,
        }
    }

    fn circuit_transition(
        &self,
        layouter: &mut impl Layouter<F>,
        state: &AssignedState,
        _witness: Value<()>,
    ) -> Result<AssignedState, Error> {
        let IvcChips { native, poseidon } = &self.chips;
        let zero: AssignedNative<F> = native.assign_fixed(layouter, F::ZERO)?;
        let zeros = [(); 4].map(|_| zero.clone());
        let mut val = state.val.clone();
        for _ in 0..N {
            val = poseidon.hash_node(layouter, native, &val, &zeros)?;
        }
        let cnt = native.add_constant(layouter, &state.cnt, F::from(N as u64))?;
        Ok(AssignedState { cnt, val })
    }
}

/// The smallest `k` such that the IVC circuit of `2^k` rows fits in them.
fn min_k<T: goldilocks_ivc::Ivc<Context = ()>, const LOG_BLOWUP: u32>() -> u32 {
    (10..=24)
        .find(|&k| {
            let model =
                circuit_model::<F, PCS<LOG_BLOWUP>>(&IvcCircuit::<T, LOG_BLOWUP>::new(k, ()), 0);
            println!("  k = {k}: {} rows, needs k = {}", model.rows, model.k);
            model.k <= k
        })
        .expect("the IVC circuit fits in 2^24 rows")
}

fn run<const N: usize, const LOG_BLOWUP: u32>(steps: usize) {
    println!(
        "STIR at rate 1/{}, {N} Poseidon permutations per step",
        1 << LOG_BLOWUP
    );
    let k = min_k::<PoseidonChain<N>, LOG_BLOWUP>();

    let start = Instant::now();
    let (mut prover, verifier) = goldilocks_ivc::setup::<PoseidonChain<N>, LOG_BLOWUP>(k, ());
    println!("IVC setup (k = {k}) completed in {:.2?}", start.elapsed());

    for i in 0..steps {
        let start = Instant::now();
        let proof = prover.prove_step(()).unwrap();
        let prove_time = start.elapsed();

        let instance = prover.instance();
        let start = Instant::now();
        verifier.verify(&instance, &proof).unwrap();
        let verify_time = start.elapsed();

        println!(
            "Step {i}: prove {prove_time:.2?}, verify {verify_time:.2?}, proof {} bytes",
            proof.len()
        );
    }
    println!("IVC reached {:?}\n", prover.instance().state());
}

fn main() {
    const N: usize = 50; // Number of Poseidon permutations per IVC step.
    const STEPS: usize = 3; // Number of IVC steps to run.

    run::<N, 3>(STEPS);
    run::<N, 4>(STEPS);
}
