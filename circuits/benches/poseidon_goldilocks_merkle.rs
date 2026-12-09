//! Benchmarks hash-based commitment schemes on a circuit proving `m` Merkle
//! paths of depth 32 over Goldilocks, whose nodes are compressed with
//! Poseidon as in Plonky2: the first 4 elements of the permutation of the two
//! children followed by 4 zeros.

use blake2b_simd::State as Blake2bState;
use criterion::{BenchmarkId, Criterion, criterion_group, criterion_main};
use ff::Field;
use midnight_circuits::{
    field::AssignedNative,
    hash::poseidon_goldilocks::{
        PoseidonGoldilocksChip, PoseidonGoldilocksConfig, WIDTH, permutation,
    },
};
use midnight_curves::{ff_ext::WithExtension, goldilocks::Goldilocks as F};
use midnight_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::*,
    poly::{
        Rotation,
        commitment::{Guard, PolynomialCommitmentScheme},
        dummy::DummyPCS,
        fri::FriPCS,
        stir::StirPCS,
    },
    transcript::{
        CircuitTranscript, Hashable, PoseidonGoldilocks, Transcript, TranscriptField,
        TranscriptHash,
    },
};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha8Rng;

const DEPTH: usize = 32;

type Digest = [F; 4];

fn compress(left: &Digest, right: &Digest) -> Digest {
    let mut state = [F::ZERO; WIDTH];
    state[..4].copy_from_slice(left);
    state[4..8].copy_from_slice(right);
    permutation(state)[..4].try_into().unwrap()
}

/// A leaf, and the siblings and positions of the nodes of its path.
#[derive(Clone)]
struct Path {
    leaf: Digest,
    siblings: Vec<Digest>,
    is_right: Vec<bool>,
}

impl Path {
    fn random(rng: &mut impl Rng) -> Self {
        let mut digest = || core::array::from_fn(|_| F::from(rng.r#gen::<u64>() >> 1));
        Path {
            leaf: digest(),
            siblings: (0..DEPTH).map(|_| digest()).collect(),
            is_right: (0..DEPTH).map(|_| rng.r#gen()).collect(),
        }
    }

    fn root(&self) -> Digest {
        let nodes = self.siblings.iter().zip(&self.is_right);
        nodes.fold(self.leaf, |node, (sibling, is_right)| match is_right {
            true => compress(sibling, &node),
            false => compress(&node, sibling),
        })
    }
}

#[derive(Clone)]
struct MerkleCircuit {
    paths: Vec<Value<Path>>,
}

#[derive(Clone)]
struct MerkleConfig {
    poseidon: PoseidonGoldilocksConfig,
    advice: [Column<Advice>; WIDTH],
    swap: Selector,
    instance: Column<Instance>,
}

impl Circuit<F> for MerkleCircuit {
    type Config = MerkleConfig;
    type FloorPlanner = SimpleFloorPlanner;
    type Params = ();

    fn without_witnesses(&self) -> Self {
        MerkleCircuit {
            paths: vec![Value::unknown(); self.paths.len()],
        }
    }

    fn configure(meta: &mut ConstraintSystem<F>) -> MerkleConfig {
        let advice = core::array::from_fn(|_| meta.advice_column());
        advice.iter().for_each(|c| meta.enable_equality(*c));
        let instance = meta.instance_column();
        meta.enable_equality(instance);

        // A row holding a node, its sibling and whether the node is a right
        // child, followed by the input of their compression.
        let swap = meta.selector();
        meta.create_gate("Merkle swap", |meta| {
            let [cur, next] = [0, 1].map(|rot| advice.map(|c| meta.query_advice(c, Rotation(rot))));
            let (node, sibling, bit) = (&cur[..4], &cur[4..8], cur[8].clone());
            let mut ids = vec![bit.clone() * (bit.clone() - Expression::Constant(F::ONE))];
            for i in 0..4 {
                let left = node[i].clone() + bit.clone() * (sibling[i].clone() - node[i].clone());
                ids.push(next[i].clone() - left.clone());
                ids.push(next[4 + i].clone() - (node[i].clone() + sibling[i].clone() - left));
                ids.push(next[8 + i].clone());
            }
            Constraints::with_selector(swap, ids)
        });

        let poseidon_advice = core::array::from_fn(|_| meta.advice_column());
        MerkleConfig {
            poseidon: PoseidonGoldilocksChip::configure(meta, poseidon_advice),
            advice,
            swap,
            instance,
        }
    }

    fn synthesize(
        &self,
        config: MerkleConfig,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        let chip = PoseidonGoldilocksChip::new(config.poseidon.clone());
        let advice = config.advice;
        for (p, path) in self.paths.iter().enumerate() {
            let mut node: Option<Vec<AssignedNative<F>>> = None;
            let mut value = path.as_ref().map(|path| path.leaf);
            for level in 0..DEPTH {
                let sibling = path.as_ref().map(|path| path.siblings[level]);
                let is_right = path.as_ref().map(|path| path.is_right[level]);
                let input = layouter.assign_region(
                    || "Merkle swap",
                    |mut region| {
                        config.swap.enable(&mut region, 0)?;
                        for i in 0..4 {
                            match &node {
                                Some(cells) => {
                                    cells[i].copy_advice(|| "node", &mut region, advice[i], 0)?;
                                }
                                None => {
                                    let v = value.map(|v| v[i]);
                                    region.assign_advice(|| "leaf", advice[i], 0, || v)?;
                                }
                            }
                            let s = sibling.map(|s| s[i]);
                            region.assign_advice(|| "sibling", advice[4 + i], 0, || s)?;
                        }
                        let bit = is_right.map(|b| if b { F::ONE } else { F::ZERO });
                        region.assign_advice(|| "is right", advice[8], 0, || bit)?;
                        let state = value.zip(sibling).zip(is_right).map(|((v, s), r)| {
                            let (left, right) = if r { (s, v) } else { (v, s) };
                            let mut state = [F::ZERO; WIDTH];
                            state[..4].copy_from_slice(&left);
                            state[4..8].copy_from_slice(&right);
                            state
                        });
                        (0..WIDTH)
                            .map(|i| {
                                let v = state.map(|s| s[i]);
                                region.assign_advice(|| "input", advice[i], 1, || v)
                            })
                            .map(|cell| cell.map(AssignedNative::from_cell))
                            .collect::<Result<Vec<_>, Error>>()
                    },
                )?;
                let output = chip.permute(&mut layouter, &input.try_into().unwrap())?;
                value = Value::from_iter(output[..4].iter().map(|c| c.value().copied()))
                    .map(|v: Vec<F>| v.try_into().unwrap());
                node = Some(output[..4].to_vec());
            }
            for (i, cell) in node.unwrap().iter().enumerate() {
                layouter.constrain_instance(cell.cell(), config.instance, 4 * p + i)?;
            }
        }
        Ok(())
    }
}

fn bench_scheme<PCS, H>(c: &mut Criterion, name: &str)
where
    PCS: PolynomialCommitmentScheme<F, Commitment: Hashable<H>>,
    H: TranscriptHash,
    F: TranscriptField<H> + WithExtension<Ext: TranscriptField<H>>,
{
    let mut rng = ChaCha8Rng::seed_from_u64(0);
    for (num_paths, k) in [(1, 10), (4, 12), (16, 14), (64, 16)] {
        let paths: Vec<_> = (0..num_paths).map(|_| Path::random(&mut rng)).collect();
        let roots: Vec<F> = paths.iter().flat_map(|p| p.root()).collect();
        let circuit = MerkleCircuit {
            paths: paths.into_iter().map(Value::known).collect(),
        };

        let params = PCS::gen_params(k);
        let vk = keygen_vk_with_k(&params, &circuit.without_witnesses(), k).unwrap();
        let pk = keygen_pk(vk, &circuit.without_witnesses()).unwrap();
        let prove = || {
            let mut transcript = CircuitTranscript::<H>::init();
            let rng = ChaCha8Rng::seed_from_u64(1);
            create_proof::<F, PCS, _, _>(
                &params,
                &pk,
                &circuit,
                0,
                &[&roots],
                &mut transcript,
                rng,
            )
            .unwrap();
            transcript.finalize()
        };
        let proof = prove();
        eprintln!(
            "merkle-proof-size/{name}/{num_paths}-paths/k={k}: {} bytes",
            proof.len()
        );
        let verifier_params = PCS::get_verifier_params(&params);
        let verify = || {
            let mut transcript = CircuitTranscript::<H>::init_from_bytes(&proof);
            let guard = prepare::<F, PCS, _>(pk.get_vk(), &[], &[&roots], &mut transcript);
            assert!(guard.unwrap().verify(&verifier_params).is_ok());
        };
        verify();

        let id = BenchmarkId::new(name, format!("{num_paths}-paths/k={k}"));
        let mut group = c.benchmark_group("merkle-prover");
        group.sample_size(10);
        group.bench_function(id.clone(), |b| b.iter(prove));
        group.finish();
        let mut group = c.benchmark_group("merkle-verifier");
        group.sample_size(10);
        group.bench_function(id, |b| b.iter(verify));
        group.finish();
    }
}

fn criterion_benchmark(c: &mut Criterion) {
    type B = Blake2bState;
    type P = PoseidonGoldilocks;
    bench_scheme::<DummyPCS, B>(c, "dummy");
    bench_scheme::<FriPCS<1>, B>(c, "FRI-rate-1/2");
    bench_scheme::<FriPCS<3>, B>(c, "FRI-rate-1/8");
    bench_scheme::<StirPCS<1>, B>(c, "STIR-rate-1/2");
    bench_scheme::<StirPCS<2>, B>(c, "STIR-rate-1/4");
    bench_scheme::<StirPCS<3>, B>(c, "STIR-rate-1/8");
    bench_scheme::<StirPCS<4>, B>(c, "STIR-rate-1/16");
    bench_scheme::<StirPCS<3, 4, 16, P>, P>(c, "STIR-Poseidon-rate-1/8");
    bench_scheme::<StirPCS<4, 4, 16, P>, P>(c, "STIR-Poseidon-rate-1/16");
}

criterion_group!(benches, criterion_benchmark);
criterion_main!(benches);
