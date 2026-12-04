//! A Fiat-Shamir sponge over Goldilocks, with the Poseidon permutation of
//! Plonky2. Its state has a rate of 8 elements and a capacity of 4.
//!
//! Absorbed elements are queued. A squeeze overwrites the rate with every chunk
//! of the queue followed by a permutation, or just permutes if the queue is
//! empty, and outputs the first two elements of the state.

use std::io::{self, Read};

use midnight_curves::goldilocks::{
    Goldilocks, GoldilocksExt2,
    poseidon::{WIDTH, permutation},
};

use crate::transcript::{FieldEncoding, Hashable, Sampleable, TranscriptHash};

/// The number of elements absorbed by a permutation.
pub const RATE: usize = 8;

/// The [Poseidon sponge over Goldilocks](self).
#[derive(Clone, Debug)]
pub struct PoseidonGoldilocks {
    state: [Goldilocks; WIDTH],
    queue: Vec<Goldilocks>,
}

impl TranscriptHash for PoseidonGoldilocks {
    type Input = Vec<Goldilocks>;
    type Output = [Goldilocks; 2];

    fn init() -> Self {
        PoseidonGoldilocks {
            state: [Goldilocks::default(); WIDTH],
            queue: vec![],
        }
    }

    fn absorb(&mut self, input: &Vec<Goldilocks>) {
        self.queue.extend(input);
    }

    fn squeeze(&mut self) -> [Goldilocks; 2] {
        if self.queue.is_empty() {
            self.state = permutation(self.state);
        }
        for chunk in self.queue.chunks(RATE) {
            self.state[..chunk.len()].copy_from_slice(chunk);
            self.state = permutation(self.state);
        }
        self.queue.clear();
        [self.state[0], self.state[1]]
    }
}

fn read_field<F: FieldEncoding>(buffer: &mut impl Read) -> io::Result<F> {
    let mut bytes = vec![0u8; F::ENCODED_LEN];
    buffer.read_exact(&mut bytes)?;
    F::decode(&bytes).ok_or_else(|| io::Error::other("Invalid field element encoding in proof"))
}

impl Hashable<PoseidonGoldilocks> for Goldilocks {
    fn to_input(&self) -> Vec<Goldilocks> {
        vec![*self]
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.encode()
    }

    fn read(buffer: &mut impl Read) -> io::Result<Self> {
        read_field(buffer)
    }
}

impl Hashable<PoseidonGoldilocks> for GoldilocksExt2 {
    fn to_input(&self) -> Vec<Goldilocks> {
        vec![self.c0, self.c1]
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.encode()
    }

    fn read(buffer: &mut impl Read) -> io::Result<Self> {
        read_field(buffer)
    }
}

impl Sampleable<PoseidonGoldilocks> for Goldilocks {
    fn sample(output: [Goldilocks; 2]) -> Self {
        output[0]
    }
}

impl Sampleable<PoseidonGoldilocks> for GoldilocksExt2 {
    fn sample(output: [Goldilocks; 2]) -> Self {
        GoldilocksExt2 {
            c0: output[0],
            c1: output[1],
        }
    }
}
