#[macro_use]
extern crate criterion;

use std::marker::PhantomData;

use blake2b_simd::State as Blake2bState;
use criterion::{BenchmarkId, Criterion};
use group::ff::Field;
use midnight_curves::{
    Bls12, Fq as Scalar,
    ff_ext::{ExtensionField, WithExtension},
};
use midnight_proofs::{
    circuit::{Cell, Layouter, SimpleFloorPlanner, Value},
    plonk::*,
    poly::{
        Rotation,
        commitment::{Guard, PolynomialCommitmentScheme},
        fflonk::Fflonk,
        kzg::KZGCommitmentScheme,
    },
    transcript::{CircuitTranscript, Hashable, Transcript},
    utils::rational::Rational,
};
use rand_core::OsRng;

fn criterion_benchmark(c: &mut Criterion) {
    #[derive(Clone)]
    struct PlonkConfig {
        a: Column<Advice>,
        b: Column<Advice>,
        c: Column<Advice>,

        sa: Column<Fixed>,
        sb: Column<Fixed>,
        sc: Column<Fixed>,
        sm: Column<Fixed>,
    }

    trait StandardCs<FF: Field> {
        fn raw_multiply<F>(
            &self,
            layouter: &mut impl Layouter<FF>,
            f: F,
        ) -> Result<(Cell, Cell, Cell), Error>
        where
            F: FnMut() -> Value<(Rational<FF>, Rational<FF>, Rational<FF>)>;
        fn raw_add<F>(
            &self,
            layouter: &mut impl Layouter<FF>,
            f: F,
        ) -> Result<(Cell, Cell, Cell), Error>
        where
            F: FnMut() -> Value<(Rational<FF>, Rational<FF>, Rational<FF>)>;
        fn copy(&self, layouter: &mut impl Layouter<FF>, a: Cell, b: Cell) -> Result<(), Error>;
    }

    #[derive(Clone)]
    struct MyCircuit<F: Field> {
        a: Value<F>,
        k: u32,
    }

    struct StandardPlonk<F: Field> {
        config: PlonkConfig,
        _marker: PhantomData<F>,
    }

    impl<FF: Field> StandardPlonk<FF> {
        fn new(config: PlonkConfig) -> Self {
            StandardPlonk {
                config,
                _marker: PhantomData,
            }
        }
    }

    impl<FF: Field> StandardCs<FF> for StandardPlonk<FF> {
        fn raw_multiply<F>(
            &self,
            layouter: &mut impl Layouter<FF>,
            mut f: F,
        ) -> Result<(Cell, Cell, Cell), Error>
        where
            F: FnMut() -> Value<(Rational<FF>, Rational<FF>, Rational<FF>)>,
        {
            layouter.assign_region(
                || "raw_multiply",
                |mut region| {
                    let mut value = None;
                    let lhs = region.assign_advice(
                        || "lhs",
                        self.config.a,
                        0,
                        || {
                            value = Some(f());
                            value.unwrap().map(|v| v.0)
                        },
                    )?;
                    let rhs = region.assign_advice(
                        || "rhs",
                        self.config.b,
                        0,
                        || value.unwrap().map(|v| v.1),
                    )?;
                    let out = region.assign_advice(
                        || "out",
                        self.config.c,
                        0,
                        || value.unwrap().map(|v| v.2),
                    )?;

                    region.assign_fixed(|| "a", self.config.sa, 0, || Value::known(FF::ZERO))?;
                    region.assign_fixed(|| "b", self.config.sb, 0, || Value::known(FF::ZERO))?;
                    region.assign_fixed(|| "c", self.config.sc, 0, || Value::known(FF::ONE))?;
                    region.assign_fixed(|| "a * b", self.config.sm, 0, || Value::known(FF::ONE))?;
                    Ok((lhs.cell(), rhs.cell(), out.cell()))
                },
            )
        }
        fn raw_add<F>(
            &self,
            layouter: &mut impl Layouter<FF>,
            mut f: F,
        ) -> Result<(Cell, Cell, Cell), Error>
        where
            F: FnMut() -> Value<(Rational<FF>, Rational<FF>, Rational<FF>)>,
        {
            layouter.assign_region(
                || "raw_add",
                |mut region| {
                    let mut value = None;
                    let lhs = region.assign_advice(
                        || "lhs",
                        self.config.a,
                        0,
                        || {
                            value = Some(f());
                            value.unwrap().map(|v| v.0)
                        },
                    )?;
                    let rhs = region.assign_advice(
                        || "rhs",
                        self.config.b,
                        0,
                        || value.unwrap().map(|v| v.1),
                    )?;
                    let out = region.assign_advice(
                        || "out",
                        self.config.c,
                        0,
                        || value.unwrap().map(|v| v.2),
                    )?;

                    region.assign_fixed(|| "a", self.config.sa, 0, || Value::known(FF::ONE))?;
                    region.assign_fixed(|| "b", self.config.sb, 0, || Value::known(FF::ONE))?;
                    region.assign_fixed(|| "c", self.config.sc, 0, || Value::known(FF::ONE))?;
                    region.assign_fixed(
                        || "a * b",
                        self.config.sm,
                        0,
                        || Value::known(FF::ZERO),
                    )?;
                    Ok((lhs.cell(), rhs.cell(), out.cell()))
                },
            )
        }
        fn copy(
            &self,
            layouter: &mut impl Layouter<FF>,
            left: Cell,
            right: Cell,
        ) -> Result<(), Error> {
            layouter.assign_region(|| "copy", |mut region| region.constrain_equal(left, right))
        }
    }

    impl<F: WithExtension> Circuit<F> for MyCircuit<F> {
        type Config = PlonkConfig;
        type FloorPlanner = SimpleFloorPlanner;
        #[cfg(feature = "circuit-params")]
        type Params = ();

        fn without_witnesses(&self) -> Self {
            Self {
                a: Value::unknown(),
                k: self.k,
            }
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> PlonkConfig {
            meta.set_minimum_degree(5);

            let a = meta.advice_column();
            let b = meta.advice_column();
            let c = meta.advice_column();

            meta.enable_equality(a);
            meta.enable_equality(b);
            meta.enable_equality(c);

            let sm = meta.fixed_column();
            let sa = meta.fixed_column();
            let sb = meta.fixed_column();
            let sc = meta.fixed_column();

            meta.create_gate("Combined add-mult", |meta| {
                let a = meta.query_advice(a, Rotation::cur());
                let b = meta.query_advice(b, Rotation::cur());
                let c = meta.query_advice(c, Rotation::cur());

                let sa = meta.query_fixed(sa, Rotation::cur());
                let sb = meta.query_fixed(sb, Rotation::cur());
                let sc = meta.query_fixed(sc, Rotation::cur());
                let sm = meta.query_fixed(sm, Rotation::cur());

                Constraints::without_selector(vec![&a * sa + &b * sb + a * b * sm - (c * sc)])
            });

            PlonkConfig {
                a,
                b,
                c,
                sa,
                sb,
                sc,
                sm,
            }
        }

        fn synthesize(
            &self,
            config: PlonkConfig,
            mut layouter: impl Layouter<F>,
        ) -> Result<(), Error> {
            let cs = StandardPlonk::new(config);

            // The blinding rows grow with the degree of the challenge field.
            for _ in 0..((1 << (self.k - 1)) - 4 * F::Ext::DEGREE) {
                let a: Value<Rational<_>> = self.a.into();
                let mut a_squared = Value::unknown();
                let (a0, _, c0) = cs.raw_multiply(&mut layouter, || {
                    a_squared = a.square();
                    a.zip(a_squared).map(|(a, a_squared)| (a, a, a_squared))
                })?;
                let (a1, b1, _) = cs.raw_add(&mut layouter, || {
                    let fin = a_squared + a;
                    a.zip(a_squared).zip(fin).map(|((a, a_squared), fin)| (a, a_squared, fin))
                })?;
                cs.copy(&mut layouter, a0, a1)?;
                cs.copy(&mut layouter, b1, c0)?;
            }

            Ok(())
        }
    }

    fn keygen<F: ProofField<Blake2bState>, PCS: PolynomialCommitmentScheme<F>>(
        k: u32,
        params: &PCS::Parameters,
    ) -> ProvingKey<F, PCS> {
        let empty_circuit: MyCircuit<F> = MyCircuit {
            a: Value::unknown(),
            k,
        };
        let vk = keygen_vk_with_k(params, &empty_circuit, k).expect("keygen_vk should not fail");
        keygen_pk(vk, &empty_circuit).expect("keygen_pk should not fail")
    }

    fn prover<F, PCS>(k: u32, params: &PCS::Parameters, pk: &ProvingKey<F, PCS>) -> Vec<u8>
    where
        F: ProofField<Blake2bState>,
        PCS: PolynomialCommitmentScheme<F, Commitment: Hashable<Blake2bState>>,
    {
        let rng = OsRng;

        let circuit: MyCircuit<F> = MyCircuit {
            a: Value::known(F::random(rng)),
            k,
        };

        let mut transcript: CircuitTranscript<Blake2bState> = CircuitTranscript::init();

        create_proof::<F, PCS, _, _>(
            params,
            pk,
            &circuit,
            #[cfg(feature = "committed-instances")]
            0,
            &[],
            &mut transcript,
            rng,
        )
        .expect("proof generation should not fail");
        transcript.finalize()
    }

    fn verifier<F, PCS>(params: &PCS::VerifierParameters, vk: &VerifyingKey<F, PCS>, proof: &[u8])
    where
        F: ProofField<Blake2bState>,
        PCS: PolynomialCommitmentScheme<F, Commitment: Hashable<Blake2bState>>,
    {
        let mut transcript: CircuitTranscript<Blake2bState> =
            CircuitTranscript::init_from_bytes(proof);
        assert!(
            prepare::<F, PCS, _>(
                vk,
                #[cfg(feature = "committed-instances")]
                &[],
                &[],
                &mut transcript
            )
            .unwrap()
            .verify(params)
            .is_ok()
        );
    }

    fn bench_scheme<F, PCS>(c: &mut Criterion, name: &str)
    where
        F: ProofField<Blake2bState>,
        PCS: PolynomialCommitmentScheme<F, Commitment: Hashable<Blake2bState>>,
    {
        let k_range = 8..=16;

        let mut keygen_group = c.benchmark_group("plonk-keygen");
        keygen_group.sample_size(10);
        for k in k_range.clone() {
            let params = PCS::gen_params(k);
            keygen_group.bench_with_input(BenchmarkId::new(name, k), &k, |b, &k| {
                b.iter(|| keygen::<F, PCS>(k, &params));
            });
        }
        keygen_group.finish();

        let mut prover_group = c.benchmark_group("plonk-prover");
        prover_group.sample_size(10);
        for k in k_range.clone() {
            let params = PCS::gen_params(k);
            let pk = keygen::<F, PCS>(k, &params);

            prover_group.bench_with_input(
                BenchmarkId::new(name, k),
                &(k, &params, &pk),
                |b, &(k, params, pk)| {
                    b.iter(|| prover(k, params, pk));
                },
            );
        }
        prover_group.finish();

        let mut verifier_group = c.benchmark_group("plonk-verifier");
        for k in k_range {
            let params = PCS::gen_params(k);
            let pk = keygen::<F, PCS>(k, &params);
            let proof = prover(k, &params, &pk);
            eprintln!("plonk-proof-size/{name}/{k}: {} bytes", proof.len());
            let verifier_params = PCS::get_verifier_params(&params);

            verifier_group.bench_with_input(
                BenchmarkId::new(name, k),
                &(&verifier_params, pk.get_vk(), &proof[..]),
                |b, &(params, vk, proof)| {
                    b.iter(|| verifier(params, vk, proof));
                },
            );
        }
        verifier_group.finish();
    }

    bench_scheme::<Scalar, KZGCommitmentScheme<Bls12>>(c, "KZG");
    bench_scheme::<Scalar, Fflonk<KZGCommitmentScheme<Bls12>, 2>>(c, "fflonk-2");
    #[cfg(feature = "dummy-pcs")]
    bench_scheme::<Scalar, midnight_proofs::poly::dummy::DummyPCS>(c, "dummy");
    #[cfg(all(feature = "dummy-pcs", feature = "dev-curves"))]
    bench_scheme::<midnight_curves::goldilocks::Goldilocks, midnight_proofs::poly::dummy::DummyPCS>(
        c,
        "dummy-goldilocks",
    );
    #[cfg(all(feature = "fri", feature = "dev-curves"))]
    {
        use midnight_curves::goldilocks::Goldilocks;
        use midnight_proofs::poly::fri::FriPCS;
        bench_scheme::<Goldilocks, FriPCS<1>>(c, "FRI-goldilocks-rate-1/2");
        bench_scheme::<Goldilocks, FriPCS<2>>(c, "FRI-goldilocks-rate-1/4");
        bench_scheme::<Goldilocks, FriPCS<3>>(c, "FRI-goldilocks-rate-1/8");
    }
    #[cfg(all(feature = "stir", feature = "dev-curves"))]
    {
        use midnight_curves::goldilocks::Goldilocks;
        use midnight_proofs::poly::stir::StirPCS;
        bench_scheme::<Goldilocks, StirPCS<1>>(c, "STIR-goldilocks-rate-1/2");
        bench_scheme::<Goldilocks, StirPCS<2>>(c, "STIR-goldilocks-rate-1/4");
        bench_scheme::<Goldilocks, StirPCS<3>>(c, "STIR-goldilocks-rate-1/8");
    }
}

criterion_group!(benches, criterion_benchmark);
criterion_main!(benches);
