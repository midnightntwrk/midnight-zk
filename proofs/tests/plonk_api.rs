#![allow(clippy::many_single_char_names)]
#![allow(clippy::op_ref)]

use std::marker::PhantomData;

use assert_matches::assert_matches;
use blake2b_simd::State;
use ff::WithSmallOrderMulGroup;
use midnight_curves::{ff_ext::WithExtension, serde::SerdeObject};
use midnight_proofs::{
    circuit::{Cell, Layouter, SimpleFloorPlanner, Value},
    dev::MockProver,
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Constraints, Error, Fixed, ProofField,
        ProvingKey, TableColumn, VerifyingKey, create_proof as create_plonk_proof, keygen_pk,
        keygen_vk, keygen_vk_with_k, prepare as prepare_plonk_proof,
    },
    poly::{
        Rotation,
        commitment::{Guard, PolynomialCommitmentScheme},
        fflonk::Fflonk,
        kzg::{KZGCommitmentScheme, params::ParamsKZG},
    },
    transcript::{CircuitTranscript, HashToField, Hashable, Transcript},
    utils::{arithmetic::Field, rational::Rational},
};
use rand_core::{CryptoRng, OsRng, RngCore};

#[test]
fn plonk_api() {
    const K: u32 = 5;

    #[derive(Clone)]
    struct PlonkConfig {
        a: Column<Advice>,
        b: Column<Advice>,
        c: Column<Advice>,
        d: Column<Advice>,
        e: Column<Advice>,

        sa: Column<Fixed>,
        sb: Column<Fixed>,
        sc: Column<Fixed>,
        sm: Column<Fixed>,
        sp: Column<Fixed>,
        sl: TableColumn,
    }

    #[allow(clippy::type_complexity)]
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
        fn public_input<F>(&self, layouter: &mut impl Layouter<FF>, f: F) -> Result<Cell, Error>
        where
            F: FnMut() -> Value<FF>;
        fn lookup_table(
            &self,
            layouter: &mut impl Layouter<FF>,
            values: &[FF],
        ) -> Result<(), Error>;
    }

    #[derive(Clone)]
    struct MyCircuit<F: Field> {
        a: Value<F>,
        lookup_table: Vec<F>,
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
                    region.assign_advice(
                        || "lhs^4",
                        self.config.d,
                        0,
                        || value.unwrap().map(|v| v.0).square().square(),
                    )?;
                    let rhs = region.assign_advice(
                        || "rhs",
                        self.config.b,
                        0,
                        || value.unwrap().map(|v| v.1),
                    )?;
                    region.assign_advice(
                        || "rhs^4",
                        self.config.e,
                        0,
                        || value.unwrap().map(|v| v.1).square().square(),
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
                    region.assign_advice(
                        || "lhs^4",
                        self.config.d,
                        0,
                        || value.unwrap().map(|v| v.0).square().square(),
                    )?;
                    let rhs = region.assign_advice(
                        || "rhs",
                        self.config.b,
                        0,
                        || value.unwrap().map(|v| v.1),
                    )?;
                    region.assign_advice(
                        || "rhs^4",
                        self.config.e,
                        0,
                        || value.unwrap().map(|v| v.1).square().square(),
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
            layouter.assign_region(
                || "copy",
                |mut region| {
                    region.constrain_equal(left, right)?;
                    region.constrain_equal(left, right)
                },
            )
        }
        fn public_input<F>(&self, layouter: &mut impl Layouter<FF>, mut f: F) -> Result<Cell, Error>
        where
            F: FnMut() -> Value<FF>,
        {
            layouter.assign_region(
                || "public_input",
                |mut region| {
                    let value = region.assign_advice(|| "value", self.config.a, 0, &mut f)?;
                    region.assign_fixed(
                        || "public",
                        self.config.sp,
                        0,
                        || Value::known(FF::ONE),
                    )?;

                    Ok(value.cell())
                },
            )
        }
        fn lookup_table(
            &self,
            layouter: &mut impl Layouter<FF>,
            values: &[FF],
        ) -> Result<(), Error> {
            layouter.assign_table(
                || "",
                |mut table| {
                    for (index, &value) in values.iter().enumerate() {
                        table.assign_cell(
                            || "table col",
                            self.config.sl,
                            index,
                            || Value::known(value),
                        )?;
                    }
                    Ok(())
                },
            )?;
            Ok(())
        }
    }

    impl<F: Field> Circuit<F> for MyCircuit<F> {
        type Config = PlonkConfig;
        type FloorPlanner = SimpleFloorPlanner;
        #[cfg(feature = "circuit-params")]
        type Params = ();

        fn without_witnesses(&self) -> Self {
            Self {
                a: Value::unknown(),
                lookup_table: self.lookup_table.clone(),
            }
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> PlonkConfig {
            let e = meta.advice_column();
            let a = meta.advice_column();
            let b = meta.advice_column();
            let sf = meta.fixed_column();
            let c = meta.advice_column();
            let d = meta.advice_column();
            let p = meta.instance_column();

            meta.enable_equality(a);
            meta.enable_equality(b);
            meta.enable_equality(c);

            let sm = meta.fixed_column();
            let sa = meta.fixed_column();
            let sb = meta.fixed_column();
            let sc = meta.fixed_column();
            let sp = meta.fixed_column();
            let sl = meta.lookup_table_column();

            /*
             *   A         B      ...  sl
             * [
             *   instance  0      ...  0
             *   a         a      ...  0
             *   a         a^2    ...  0
             *   a         a      ...  0
             *   a         a^2    ...  0
             *   ...       ...    ...  ...
             *   ...       ...    ...  instance
             *   ...       ...    ...  a
             *   ...       ...    ...  a
             *   ...       ...    ...  0
             * ]
             */

            meta.lookup("lookup", None, |meta| {
                let a_ = meta.query_any(a, Rotation::cur());
                vec![(a_, sl)]
            });

            meta.create_gate("Combined add-mult", |meta| {
                let d = meta.query_advice(d, Rotation::next());
                let a = meta.query_advice(a, Rotation::cur());
                let sf = meta.query_fixed(sf, Rotation::cur());
                let e = meta.query_advice(e, Rotation::prev());
                let b = meta.query_advice(b, Rotation::cur());
                let c = meta.query_advice(c, Rotation::cur());

                let sa = meta.query_fixed(sa, Rotation::cur());
                let sb = meta.query_fixed(sb, Rotation::cur());
                let sc = meta.query_fixed(sc, Rotation::cur());
                let sm = meta.query_fixed(sm, Rotation::cur());
                Constraints::without_selector(vec![
                    &a * sa + &b * sb + a * b * sm - (c * sc) + sf * (d * e),
                ])
            });

            meta.create_gate("Public input", |meta| {
                let a = meta.query_advice(a, Rotation::cur());
                let p = meta.query_instance(p, Rotation::cur());
                let sp = meta.query_fixed(sp, Rotation::cur());

                Constraints::without_selector(vec![sp * (a - p)])
            });

            meta.enable_equality(sf);
            meta.enable_equality(e);
            meta.enable_equality(d);
            meta.enable_equality(p);
            meta.enable_equality(sm);
            meta.enable_equality(sa);
            meta.enable_equality(sb);
            meta.enable_equality(sc);
            meta.enable_equality(sp);

            PlonkConfig {
                a,
                b,
                c,
                d,
                e,
                sa,
                sb,
                sc,
                sm,
                sp,
                sl,
            }
        }

        fn synthesize(
            &self,
            config: PlonkConfig,
            mut layouter: impl Layouter<F>,
        ) -> Result<(), Error> {
            let cs = StandardPlonk::new(config);

            let _ = cs.public_input(&mut layouter, || Value::known(F::ONE + F::ONE))?;

            for _ in 0..10 {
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

            cs.lookup_table(&mut layouter, &self.lookup_table)?;

            Ok(())
        }
    }

    macro_rules! common {
        ($field:ident) => {{
            let a = $field::from(2834758237) * $field::ZETA;
            let instance = $field::ONE + $field::ONE;
            let lookup_table = vec![instance, a, a, $field::ZERO];
            (a, instance, lookup_table)
        }};
    }

    macro_rules! bad_keys {
        ($field: ident, $scheme:ty) => {{
            let (_, _, lookup_table) = common!($field);
            let empty_circuit: MyCircuit<$field> = MyCircuit {
                a: Value::unknown(),
                lookup_table: lookup_table.clone(),
            };

            // Check that we get an error if we try to initialize the proving key with a value of
            // k that is too small for the minimum required number of rows.
            let much_too_small_params= <$scheme as PolynomialCommitmentScheme<$field>>::gen_params(1);
            assert_matches!(
                keygen_vk_with_k::<_, $scheme, _>(&much_too_small_params, &empty_circuit, 1),
                Err(Error::NotEnoughRowsAvailable {
                    current_k: 1,
                })
            );

            // Check that we get an error if we try to initialize the proving key with a value of
            // k that is too small for the number of rows the circuit uses.
            let slightly_too_small_params = <$scheme as PolynomialCommitmentScheme<$field>>::gen_params(K-1);
            assert_matches!(
                keygen_vk_with_k::<_, $scheme, _>(&slightly_too_small_params, &empty_circuit, K - 1),
                Err(Error::NotEnoughRowsAvailable {
                    current_k,
                }) if current_k == K - 1
            );
        }};
    }

    fn keygen<F, Scheme>(params: &mut Scheme::Parameters) -> ProvingKey<F, Scheme>
    where
        F: HashToField + WithSmallOrderMulGroup<3> + WithExtension + Ord,
        Scheme: PolynomialCommitmentScheme<F>,
    {
        let (_, _, lookup_table) = common!(F);
        let empty_circuit: MyCircuit<F> = MyCircuit {
            a: Value::unknown(),
            lookup_table,
        };

        // Initialize the proving key
        let vk = keygen_vk(params, &empty_circuit).expect("keygen_vk should not fail");

        keygen_pk(vk, &empty_circuit).expect("keygen_pk should not fail")
    }

    fn create_proof<F, Scheme, T, R>(
        rng: R,
        params: &Scheme::Parameters,
        pk: &ProvingKey<F, Scheme>,
    ) -> Vec<u8>
    where
        F: ProofField<T::Hash> + SerdeObject,
        Scheme: PolynomialCommitmentScheme<F>,
        Scheme::Commitment: Hashable<T::Hash>,
        T: Transcript,
        R: RngCore + CryptoRng,
    {
        let (a, instance, lookup_table) = common!(F);

        let circuit: MyCircuit<F> = MyCircuit {
            a: Value::known(a),
            lookup_table,
        };

        let mut transcript = T::init();

        create_plonk_proof::<F, Scheme, _, _>(
            params,
            pk,
            &circuit,
            #[cfg(feature = "committed-instances")]
            0,
            &[&[instance]],
            &mut transcript,
            rng,
        )
        .expect("proof generation should not fail");

        // Check this circuit is satisfied.
        let prover = match MockProver::run(&circuit, vec![vec![instance]]) {
            Ok(prover) => prover,
            Err(e) => panic!("{e:?}"),
        };
        assert_eq!(prover.verify(), Ok(()));

        transcript.finalize()
    }

    fn verify_proof<F, Scheme, T>(
        params_verifier: &Scheme::VerifierParameters,
        vk: &VerifyingKey<F, Scheme>,
        proof: &[u8],
    ) where
        F: ProofField<T::Hash> + SerdeObject,
        Scheme: PolynomialCommitmentScheme<F>,
        Scheme::Commitment: Hashable<T::Hash>,
        T: Transcript,
    {
        let (_, instance, _) = common!(F);
        let pubinputs = [instance];

        let mut transcript = T::init_from_bytes(proof);

        let verifier = prepare_plonk_proof(
            vk,
            #[cfg(feature = "committed-instances")]
            &[],
            &[&pubinputs[..]],
            &mut transcript,
        )
        .unwrap();

        assert!(verifier.verify(params_verifier).is_ok());
    }

    use midnight_curves::{Bls12, Fq as Scalar};

    type Scheme = KZGCommitmentScheme<Bls12>;
    bad_keys!(Scalar, Scheme);

    let rng = OsRng;
    let mut params = ParamsKZG::<Bls12>::unsafe_setup(K, rng);

    let pk = keygen::<Scalar, Scheme>(&mut params);

    let proof = create_proof::<Scalar, Scheme, CircuitTranscript<State>, _>(rng, &params, &pk);

    verify_proof::<_, _, CircuitTranscript<State>>(
        &params.verifier_params(),
        pk.get_vk(),
        &proof[..],
    );

    // fflonk combining up to 2 and up to 4 polynomials.
    fn fflonk_roundtrip<const LOG2_T_MAX: u32>() {
        bad_keys!(Scalar, Fflonk<Scheme, LOG2_T_MAX>);

        let mut params = Fflonk::<Scheme, LOG2_T_MAX>::gen_params(K);

        let pk = keygen::<Scalar, Fflonk<Scheme, LOG2_T_MAX>>(&mut params);

        let proof = create_proof::<Scalar, Fflonk<Scheme, LOG2_T_MAX>, CircuitTranscript<State>, _>(
            OsRng, &params, &pk,
        );

        verify_proof::<_, _, CircuitTranscript<State>>(
            &params.verifier_params(),
            pk.get_vk(),
            &proof[..],
        );
    }
    fflonk_roundtrip::<1>();
    fflonk_roundtrip::<2>();

    #[cfg(feature = "dummy-pcs")]
    {
        use midnight_proofs::poly::dummy::DummyPCS;
        bad_keys!(Scalar, DummyPCS);

        let mut params = <DummyPCS as PolynomialCommitmentScheme<Scalar>>::gen_params(K);
        let pk = keygen::<Scalar, DummyPCS>(&mut params);
        let proof =
            create_proof::<Scalar, DummyPCS, CircuitTranscript<State>, _>(OsRng, &params, &pk);
        verify_proof::<_, _, CircuitTranscript<State>>(&(), pk.get_vk(), &proof[..]);
    }

    #[cfg(all(feature = "dummy-pcs", feature = "dev-curves"))]
    {
        use midnight_curves::goldilocks::Goldilocks;
        use midnight_proofs::poly::dummy::DummyPCS;
        // Challenges in a quadratic extension double the blinding rows.
        const K: u32 = 6;
        bad_keys!(Goldilocks, DummyPCS);

        let mut params = <DummyPCS as PolynomialCommitmentScheme<Goldilocks>>::gen_params(K);
        let pk = keygen::<Goldilocks, DummyPCS>(&mut params);
        let proof =
            create_proof::<Goldilocks, DummyPCS, CircuitTranscript<State>, _>(OsRng, &params, &pk);
        verify_proof::<_, _, CircuitTranscript<State>>(&(), pk.get_vk(), &proof[..]);
    }

    #[cfg(feature = "fri")]
    {
        use midnight_proofs::poly::fri::FriPCS;
        bad_keys!(Scalar, FriPCS);

        let mut params = <FriPCS as PolynomialCommitmentScheme<Scalar>>::gen_params(K);
        let pk = keygen::<Scalar, FriPCS>(&mut params);
        let proof =
            create_proof::<Scalar, FriPCS, CircuitTranscript<State>, _>(OsRng, &params, &pk);
        verify_proof::<_, _, CircuitTranscript<State>>(&(), pk.get_vk(), &proof[..]);
    }

    #[cfg(all(feature = "fri", feature = "dev-curves"))]
    {
        use midnight_curves::goldilocks::Goldilocks;
        use midnight_proofs::poly::fri::FriPCS;
        // Challenges in a quadratic extension double the blinding rows.
        const K: u32 = 6;
        bad_keys!(Goldilocks, FriPCS);

        let mut params = <FriPCS as PolynomialCommitmentScheme<Goldilocks>>::gen_params(K);
        let pk = keygen::<Goldilocks, FriPCS>(&mut params);
        let proof =
            create_proof::<Goldilocks, FriPCS, CircuitTranscript<State>, _>(OsRng, &params, &pk);
        verify_proof::<_, _, CircuitTranscript<State>>(&(), pk.get_vk(), &proof[..]);
    }

    #[cfg(all(feature = "stir", feature = "dev-curves"))]
    {
        use midnight_curves::goldilocks::Goldilocks;
        use midnight_proofs::poly::stir::StirPCS;
        // Challenges in a quadratic extension double the blinding rows.
        const K: u32 = 6;
        bad_keys!(Goldilocks, StirPCS);

        let mut params = <StirPCS as PolynomialCommitmentScheme<Goldilocks>>::gen_params(K);
        let pk = keygen::<Goldilocks, StirPCS>(&mut params);
        let proof =
            create_proof::<Goldilocks, StirPCS, CircuitTranscript<State>, _>(OsRng, &params, &pk);
        verify_proof::<_, _, CircuitTranscript<State>>(&(), pk.get_vk(), &proof[..]);

        use midnight_proofs::transcript::PoseidonGoldilocks as P;
        type S = StirPCS<1, 4, 16, P>;
        let mut params = <S as PolynomialCommitmentScheme<Goldilocks>>::gen_params(K);
        let pk = keygen::<Goldilocks, S>(&mut params);
        let proof = create_proof::<Goldilocks, S, CircuitTranscript<P>, _>(OsRng, &params, &pk);
        verify_proof::<_, _, CircuitTranscript<P>>(&(), pk.get_vk(), &proof[..]);
    }
}
