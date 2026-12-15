# Changelog

We use [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

* MAJOR: Incremented on incompatible API changes
* MINOR: Incremented on backward-compatible API changes that may affect the VKs
* PATCH: Incremented on minor changes and bug fixes that do not alter the VKs

## [Unreleased]
### Changed
* `utils::util::big_to_fe` builds the field element from the 64-bit digits of the integer instead of its decimal representation, and the range-check chip computes the base of a decomposition once instead of once per limb of each partial sum. Witness generation is faster and no circuit changes [#700](https://github.com/midnightntwrk/midnight-zk/pull/700)
* The constants of a field emulation (the emulated modulus, the powers of the base and their remainders modulo the auxiliary moduli) are computed once when the field chip is configured, and the witness generation of the foreign-field and foreign-curve gates reads them from its configuration instead of recomputing them on every call. No circuit changes [#701](https://github.com/midnightntwrk/midnight-zk/pull/701)
### Fixed
* `NativeGadget::bounded_of_element`, and hence `lower_than`, returns a synthesis error on a known value that does not fit in the bound instead of panicking [#746](https://github.com/midnightntwrk/midnight-zk/pull/746)

## [8.0.0-rc.2]
### Added
* `AssertionInstructions::assert_not_equal_to_many_fixed`, which asserts that an element differs from all the given constants; the native chip checks two constants per row, or three per row if they sum to zero, and the foreign Weierstrass chip uses it to compare x-coordinates [#682](https://github.com/midnightntwrk/midnight-zk/pull/682)
* `Accumulator::is_collapsed_with` and `Msm::is_collapsed_with`, which check that an accumulator or MSM has the shape `assign_collapsed` assigns
* `EccInstructions::point_from_coordinates_without_subgroup_check`, which creates a point from its coordinates without enforcing subgroup membership with constraints [#654](https://github.com/midnightntwrk/midnight-zk/pull/654)
* `verifier::InCircuitKZGEngine`, the `KZGEngine`s whose KZG proofs can be verified in-circuit, bounding the KZG types of the in-circuit verifier [#644](https://github.com/midnightntwrk/midnight-zk/pull/644)
### Fixed
* The in-circuit verifier asserts that the instances fit in the domain of the verified circuit, as the out-of-circuit verifier does; this changes the VKs of circuits that verify proofs in-circuit [#689](https://github.com/midnightntwrk/midnight-zk/pull/689)
* `NativeGadget::leq_fixed` and `greater_than_fixed` return the correct result when the bound is the largest field element `p - 1`, where `bound + 1` used to wrap around to 0 [#689](https://github.com/midnightntwrk/midnight-zk/pull/689)
* `BigUintGadget::assign_biguint` panics with a descriptive message on `nb_bits = 0` instead of underflowing [#689](https://github.com/midnightntwrk/midnight-zk/pull/689)
* Foreign Weierstrass incomplete point addition asserts that its operands are not the identity and have different x-coordinates, so the chip is sound on curve points outside the prime-order subgroup; this changes the VKs of circuits that use the chip [#678](https://github.com/midnightntwrk/midnight-zk/pull/678)
* Foreign Weierstrass `k_out_of_n_points` normalizes the table coordinates, so the selected points are well-formed [#668](https://github.com/midnightntwrk/midnight-zk/pull/668)
* The foreign Weierstrass and Edwards ECC chips keep the dynamic-lookup tag counter in their config, so chips built with separate `new()` calls on the same config no longer reuse table tags [#658](https://github.com/midnightntwrk/midnight-zk/pull/658)
* `BigUintGadget::mod_exp` reduces its result modulo `m` for every exponent, also when `n = 0` or `n = 1`, and rejects `m = 0` for every exponent [#595](https://github.com/midnightntwrk/midnight-zk/issues/595)
* `BigUintGadget::div_rem` returns a synthesis error on a zero divisor instead of panicking [#595](https://github.com/midnightntwrk/midnight-zk/issues/595)
* Foreign Weierstrass `point_from_coordinates` no longer assigns the identity as the off-circuit value of points outside the prime-order subgroup (BLS12-381); such coordinates are now rejected [#654](https://github.com/midnightntwrk/midnight-zk/pull/654)
* `CircuitCurve::coordinates` for P256 returns `None` on the identity, as on the other Weierstrass curves [#654](https://github.com/midnightntwrk/midnight-zk/pull/654)
* `CircuitCurve::from_xy` for Jubjub checks the curve equation on both coordinates. [#654](https://github.com/midnightntwrk/midnight-zk/pull/654)
* `VectorInstructions::trim_beginning` with `n_elems > M` and the `AssignedVector` comparisons with a constant longer than `M` (`is_equal_to_fixed`, `assert_equal_to_fixed` and their negations) panic with a descriptive message instead of underflowing. [#662](https://github.com/midnightntwrk/midnight-zk/pull/662)
### Changed
* The native chip computes `add_and_double_mul` with a constant `x` as a linear combination of `y` and `z`, which changes the VKs of circuits where this happens [#865](https://github.com/midnightntwrk/midnight-zk/pull/865)
* `CircuitCurve::from_xy` for BLS12-381 and BN256 relies on the curve-equation check of `CurveAffine::from_xy` instead of repeating it [#675](https://github.com/midnightntwrk/midnight-zk/pull/675)
* The in-circuit verifier evaluates every sum in the verified circuit's expressions as a single linear combination, with constants folded into its coefficients, and multiplies up to four factors per row with the quartic gate, which changes the VKs of circuits that verify proofs in-circuit [#683](https://github.com/midnightntwrk/midnight-zk/pull/683)
* The native chip computes `is_equal_to_fixed` in one row, enabling the arithmetic and quartic gates together [#682](https://github.com/midnightntwrk/midnight-zk/pull/682)
* The native chip computes `pow` in base 4 with the quartic gate, using at most two rows per two bits of the exponent [#682](https://github.com/midnightntwrk/midnight-zk/pull/682)
* The native chip computes `and` over several bits with the quartic gate, multiplying up to three more bits per row [#682](https://github.com/midnightntwrk/midnight-zk/pull/682)
* The native chip has a quartic gate, `v4 = v0 * v1 * v2 * v3 + a * v0 * v1 + b * v0` for fixed `a` and `b`, whose selector adds a fixed column to every circuit using the native chip, which changes their VKs [#682](https://github.com/midnightntwrk/midnight-zk/pull/682)
* Foreign Weierstrass `point_from_coordinates` enforces membership in the prime-order subgroup on curves with a non-trivial cofactor (BLS12-381), as documented in `EccInstructions` [#654](https://github.com/midnightntwrk/midnight-zk/pull/654)
* Document that `EccInstructions` (and the foreign Weierstrass chip) only guarantee completeness and soundness on the large prime-order subgroup component of a point, not on its torsion component, e.g. the GLV-based MSM [#659](https://github.com/midnightntwrk/midnight-zk/pull/659)
* `AssignmentInstructions::as_constant`, the constant an assigned element is known to encode at circuit-construction time, if any [#655](https://github.com/midnightntwrk/midnight-zk/pull/655)
* `RangeCheckChip`, which records assertions `x < 2^n` during synthesis and lays them out when loaded, in rows of `G` groups of four lanes looked up against a tag shared by the row, one output per group and a link between consecutive groups; the chips built on a configuration share their recorded assertions, and loading any of them lays out all of them [#631](https://github.com/midnightntwrk/midnight-zk/pull/631)
### Changed
* Native and emulated field arithmetic and the foreign MSM use `as_constant` to simplify operations with constant operands, which changes the VKs of circuits that use them [#655](https://github.com/midnightntwrk/midnight-zk/pull/655)
* `ForeignWeierstrassEccChip::double` gives its result the identity flag of its input, and `incomplete_add` the constant false, instead of assigning a new flag and asserting it equal to that of the input. This changes the verifying keys of circuits using the chip [#660](https://github.com/midnightntwrk/midnight-zk/pull/660)
* `NativeChip::assign` and `assign_many` create elements that are not assigned to a cell yet: an element is assigned to the first cell it is copied to (or to the cell of an element it is constrained to be equal to), saving the rows of the assignment. Unused elements are never assigned. This changes the verifying keys of all circuits [#620](https://github.com/midnightntwrk/midnight-zk/pull/620)
* `AssignedNative<F>` is a struct instead of an alias of `AssignedCell<F, F>`; convert from `AssignedCell<F, F>` with `AssignedNative::from_cell` and to it with `From`. Two `AssignedNative`s are equal iff they are assigned to the same cell, or neither is assigned to a cell and one is a clone of the other [#620](https://github.com/midnightntwrk/midnight-zk/pull/620)
* The in-circuit fflonk `multi_prepare` returns `Error::Synthesis` when a query's label is not among its commitment's labels, instead of opening the commitment as a single polynomial under that label
* The in-circuit fflonk `multi_prepare` returns `Error::Synthesis` when a polynomial is queried twice at the same point, as the in-circuit KZG `multi_prepare` does, instead of keeping only the last evaluation
* `NativeGadget` has no generic chips: it holds a `NativeChip` and a `RangeCheckChip`, which performs all of its range checks, decompositions included; its `FromScratch` configuration is the pair of their configurations. This changes the verifying keys of every circuit [#631](https://github.com/midnightntwrk/midnight-zk/pull/631)
* BREAKING: the `configure` functions of `FieldChip`, `ForeignWeierstrassEccChip` and `ForeignEdwardsEccChip`, and the `bounds` of their gates, no longer take `nb_parallel_range_checks` and `max_bit_len`: the carry bounds are the next powers of two [#631](https://github.com/midnightntwrk/midnight-zk/pull/631)
* The in-circuit `Fflonk<PCS, LOG2_T_MAX>` requires `PCS: InterleavedCommit<F, LOG2_T_MAX>`, as `InterleavedCommit` of `midnight-proofs` now takes `LOG2_T_MAX` [#677](https://github.com/midnightntwrk/midnight-zk/pull/677)
* BREAKING: `ForeignWeierstrassEccChip::configure` takes the `max_bit_len` of the range-check chip: the carries of the unified identity whose size the chip does not take are split as `c_lo + 2^s·c_hi`, with `c_hi` in a column after `cond`, and `nb_foreign_ecc_chip_columns` accounts for those columns. This changes the verifying keys of circuits using the chip [#660](https://github.com/midnightntwrk/midnight-zk/pull/660)
* `FieldChip::as_public_input` asserts canonicity by comparing its packed limbs (the batches of the public input) with `m - 1` lexicographically, batch by batch, instead of comparing the bits of `x` with `m`. This changes the verifying keys of circuits with foreign-field public inputs [#660](https://github.com/midnightntwrk/midnight-zk/pull/660)
* BREAKING: `ComparisonInstructions::leq_fixed` has no default implementation, as it cannot handle the wrap-around of `bound + 1` generically [#689](https://github.com/midnightntwrk/midnight-zk/pull/689)
### Removed
* The `decomposition` module: `P2RDecompositionChip`, `Pow2RangeChip`, `CoreDecompositionInstructions` and `Pow2RangeInstructions`, replaced by `RangeCheckChip` [#631](https://github.com/midnightntwrk/midnight-zk/pull/631)
* BREAKING: `ForeignEdwardsEccChip::as_known_constant`. Use `AssignmentInstructions::as_constant` [#655](https://github.com/midnightntwrk/midnight-zk/pull/655)

## [8.0.0-rc.1]
### Added
* `ScalarChip<F>`, `CurveChip<E>` and `AssignedG1<E>`, the chip and point types of the in-circuit verifier [#638](https://github.com/midnightntwrk/midnight-zk/pull/638)
* `InCircuitPCS::squeeze_evaluation_point`, mirroring `PolynomialCommitmentScheme::squeeze_evaluation_point`, and `InCircuitPCS::OffCircuitPCS`, the off-circuit scheme of the proofs the gadget verifies [#570](https://github.com/midnightntwrk/midnight-zk/pull/570)
* `CommitmentBases`, the labelled points of an off-circuit commitment [#570](https://github.com/midnightntwrk/midnight-zk/pull/570)
* in-circuit verifier and dependency of the whole library on DefaultPCS [#575](https://github.com/midnightntwrk/midnight-zk/pull/575)
* Merkle Mountain Range module (`mmr`): append-only accumulator with membership and prefix proofs [#509](https://github.com/midnightntwrk/midnight-zk/pull/509)
* `VerifierGadget::assign_unbound_vk`, which witnesses a verifying key (commitments included) as an `UnboundVk`, usable only after binding it to a hash with `bind_vk_to_hash` [#572](https://github.com/midnightntwrk/midnight-zk/pull/572)
* `Point`/`AssignedPoint` enums and flat-triple `Msm`/`AssignedMsm` representation to distinguish variable-base from globally-fixed bases [#430](https://github.com/midnightntwrk/midnight-zk/pull/430)
* `AssignedKZGCommitment` enum as the in-circuit analog of `KZGCommitment` [#430](https://github.com/midnightntwrk/midnight-zk/pull/430)
* `fixed_base_msm` on the foreign Edwards chip: public fixed-base MSM for compile-time-constant bases, backed by the internal Lim-Lee comb `fixed_base_comb_msm` with a fixed comb width [#467](https://github.com/midnightntwrk/midnight-zk/pull/467)
* Add tests compile time generics checks for `VectorGadget` and tests for `resize` [#464](https://github.com/midnightntwrk/midnight-zk/pull/465)

### Fixed
* The foreign `assigned_to_le_chunks` enforces `nb_chunks` when `nb_bits_per_chunk` does not divide the limb size [#625](https://github.com/midnightntwrk/midnight-zk/issues/625)
* The foreign `assigned_to_le_bits` with `enforce_canonical = false` normalizes its input, so it is satisfiable on non-canonical limbs [#625](https://github.com/midnightntwrk/midnight-zk/issues/625)
* The foreign `msm` caps the bound of merged scalars at the scalar field size, so `p256().msm` no longer panics when a base appears twice [#625](https://github.com/midnightntwrk/midnight-zk/issues/625)
* The foreign Weierstrass `mul_by_constant` accepts the identity base with a scalar wider than 128 bits [#625](https://github.com/midnightntwrk/midnight-zk/issues/625)
* `assign_lower_than_fixed` and `assert_lower_than_fixed` panic on a zero bound, instead of returning 0 or underflowing [#625](https://github.com/midnightntwrk/midnight-zk/issues/625)
* The native Edwards `point_from_coordinates` makes the circuit unsatisfiable on a point off the curve or outside the subgroup, instead of panicking [#625](https://github.com/midnightntwrk/midnight-zk/issues/625)
* The Poseidon partial rounds propagate the errors of assigning their auxiliary advice [#625](https://github.com/midnightntwrk/midnight-zk/issues/625)
* The native Edwards `msm` panics when scalars and bases have different lengths, as documented, instead of dropping terms [#622](https://github.com/midnightntwrk/midnight-zk/issues/622)
* The native Edwards `msm` returns the identity on empty input instead of panicking [#622](https://github.com/midnightntwrk/midnight-zk/issues/622)
* The verifier gadget accepts an empty instance column, which evaluates to zero, instead of panicking [#569](https://github.com/midnightntwrk/midnight-zk/pull/569)
* The verifier gadget no longer misreads the fixed evaluations of a circuit with a fixed column queried at more than one rotation [#547](https://github.com/midnightntwrk/midnight-zk/pull/547)
* Fix cost model to pass correct number of committed instances [#280](https://github.com/midnightntwrk/midnight-zk/pull/280)

### Changed
* BREAKING: Adjust blinding factors for FFLONK protocol [#680](https://github.com/midnightntwrk/midnight-zk/pull/680)
* BREAKING: `SelfEmulation`, `BlstrsEmulation` and `BnEmulation` are removed. The verifier is generic over the native field `F` and `PCS: InCircuitPCS<F>` (`VerifierGadget<F, PCS>`, `AssignedVk<F, PCS>`, ...), and the KZG types over the pairing engine `E` (`Msm<E>`, `Accumulator<E>`, `AssignedKZGMultiCommitment<E>`, ...). `KZGCommitmentScheme<E>` implements `InCircuitPCS<E::Fr>` for any engine, and assigns points without a subgroup check on every curve [#638](https://github.com/midnightntwrk/midnight-zk/pull/638)
* BREAKING: the transcript is a parameter of the in-circuit verifier, as it is off-circuit: `InCircuitTranscript<F>` is implemented by `PoseidonTranscriptGadget<F>` (formerly `TranscriptGadget`), `parse_trace`, `verify_algebraic_constraints` and `prepare` take an initialised `&mut T` instead of the proof, and the `InCircuitPCS` methods are generic over it. Like `Transcript`, it reads and absorbs values through `read` and `common`, which take any `InCircuitHashable` (implemented by `AssignedNative<F>` and `AssignedKZGMultiCommitment<E>`), and `InCircuitPCS::commitment_as_public_input` and `InCircuitPCS::common_commitment` are removed [#638](https://github.com/midnightntwrk/midnight-zk/pull/638)
* BREAKING: `InCircuitPCS::AssignedVerificationGuard`, returned by `multi_prepare` and `prepare`, is the in-circuit counterpart of `VerificationGuard`, and `InCircuitPCS::CommitmentChip` the chip of its commitments. The KZG accumulator methods of `VerifierGadget` move to `AssignedAccumulator` (`assign_collapsed`, `in_circuit_as_public_input`, `constrain_as_public_input`, `constrain_as_public_input_with_committed_scalars` and `accumulate`), taking their chips as arguments [#638](https://github.com/midnightntwrk/midnight-zk/pull/638)
* BREAKING: `VerifierGadget::new` takes no sponge chip: `bind_vk_to_hash` and `AssignedAccumulator::accumulate` take the hash chip, and `vk_hash` and `Accumulator::accumulate` the matching `HashCPU` [#638](https://github.com/midnightntwrk/midnight-zk/pull/638)
* The `InCircuitPCS` methods take the layouter and their chips first, followed by the arguments of their off-circuit counterparts in the same order [#638](https://github.com/midnightntwrk/midnight-zk/pull/638)
* BREAKING: the off-circuit schemes implement `InCircuitPCS` themselves (`KZGCommitmentScheme`, and `Fflonk` over any of them), replacing `InCircuitKZG` and `InCircuitFflonk`, and `InCircuitPCS::OffCircuitPCS` is removed. `SelfEmulation::PCS` is removed too: the PCS is a parameter of `VerifierGadget<S, PCS>`, `AssignedVk<S, PCS>`, `UnboundVk<S, PCS>`, `VerifierTrace<S, PCS>`, `fixed_bases`, `fixed_base_labels` and `vk_hash` [#634](https://github.com/midnightntwrk/midnight-zk/pull/634)
* The in-circuit KZG multi-open orders its point sets with `kzg::point_set_order`, as the off-circuit one does [#583](https://github.com/midnightntwrk/midnight-zk/pull/583)
* The in-circuit fflonk evaluates a chunk at all the roots of a point at once: one product per polynomial and one linear combination per root, instead of Horner per root, sharing the powers of the root between chunks [#583](https://github.com/midnightntwrk/midnight-zk/pull/583)
* The in-circuit fflonk splits groups into `fflonk::balanced_chunks`, as off-circuit [#579](https://github.com/midnightntwrk/midnight-zk/pull/579)
* The in-circuit KZG multi-open collapses the combined commitment of a point set only if it has at least `COLLAPSE_THRESHOLD` variable bases, as the off-circuit verifier does [#579](https://github.com/midnightntwrk/midnight-zk/pull/579)
* BREAKING: `AssignedMsm::assign` is replaced by `AssignedMsm::assign_collapsed`, which assigns a collapsed MSM: fixed-base terms and a single variable-base point with the constant scalar 1, instead of a witnessed one, so accumulating it keeps its scalars as short as the accumulation challenge. `AssignedAccumulator::assign` is removed; `VerifierGadget::assign_collapsed_accumulator` assigns both sides with `assign_collapsed` [#579](https://github.com/midnightntwrk/midnight-zk/pull/579)
* The verifier gadget reads the `cs_degree` quotient limbs as one group and opens them one by one, deriving the first limb's evaluation, rather than opening the combination of their commitments, scaled by full-width scalars [#582](https://github.com/midnightntwrk/midnight-zk/pull/582)
* BREAKING: `ForeignWeierstrassEccChip::configure` takes shared fixed columns. The chip enforces point addition and doubling with a single custom identity, replacing the `slope`, `tangent` and `lambda_squared` gates, and checks that points are on the curve with foreign-field arithmetic, removing the `on_curve` gate. This changes the verifying keys of circuits using the chip [#589](https://github.com/midnightntwrk/midnight-zk/pull/589)
* The auxiliary moduli of Secp256r1's base field over BLS12-381's scalar field are now 2^118 and 2^118 - 270 [#589](https://github.com/midnightntwrk/midnight-zk/pull/589)
* The foreign-field multiplication and foreign Weierstrass ECC identities use Karatsuba, with fewer multiplications per identity and unchanged constraints [#589](https://github.com/midnightntwrk/midnight-zk/pull/589)
* `verifier::fixed_bases` reads the labels carried by the verifying-key commitment, rather than assuming one commitment per fixed polynomial, and `fixed_base_labels` takes the constraint system and lets the new `InCircuitPCS::fixed_base_labels` group its fixed polynomials, returning the labels in the same order [#570](https://github.com/midnightntwrk/midnight-zk/pull/570)
* BREAKING: `SelfEmulation::PCS` declares the in-circuit PCS of the verified proofs; `AssignedVk` and the `VerifierGadget` methods drop their PCS generic [#570](https://github.com/midnightntwrk/midnight-zk/pull/570)
* `InCircuitPCS::assign_commitment` assigns a commitment to a group of polynomials, from its off-circuit value; add `InCircuitPCS::commitment_as_public_input`, and require `InCircuitPCS::AssignedCommitment: Instantiable`, with the commitments of `InCircuitPCS::OffCircuitPCS` as off-circuit values [#572](https://github.com/midnightntwrk/midnight-zk/pull/572)
* `AssignedVk` holds an `AssignedEvaluationDomain` with assigned `k` and `omega` (and in-circuit derived `omega_inv` and `n = 2^k`) [#461](https://github.com/midnightntwrk/midnight-zk/pull/461)
* The KZG verifier gadget computes the quotient `(q - r(x3)) / Π_i (x3 - point_i)` of each point set directly from the barycentric weights, without building the Lagrange bases [#565](https://github.com/midnightntwrk/midnight-zk/pull/565)
* Remove the linearization from the verifier gadget, mirroring `midnight-proofs`: the simple selectors are opened through the phase-0 group and `AssignedVk` no longer holds one commitment per simple selector [#566](https://github.com/midnightntwrk/midnight-zk/pull/566)
* `PreComputedRoundCPU::init` derives Poseidon's CPU partial-round pre-computation once per field and caches it [#527](https://github.com/midnightntwrk/midnight-zk/pull/527)
* Change the signature of `ForeignEdwardsEccChip::from_canonical_compressed_bytes` to derive the subgroup point from assigned bytes instead of requiring a caller-supplied point witness [#540](https://github.com/midnightntwrk/midnight-zk/pull/540)
* `verifier::fixed_bases` reads the fixed bases from `VerifyingKey::phase0_commitment` and `VerifyingKey::simple_selector_commitments` [#547](https://github.com/midnightntwrk/midnight-zk/pull/547)
* The verifier gadget reads and opens the fixed evaluations through the phase-0 group, matching the off-circuit verifier. `AssignedVk` holds the group commitment and one commitment per simple selector, in place of one commitment per fixed column [#547](https://github.com/midnightntwrk/midnight-zk/pull/547)
* Adapt the verifier gadget to the advice columns being committed as part of the phase-1 argument group: the advice commitments are read with the logup multiplicities as one group, and the advice evaluations are read and opened through it [#543](https://github.com/midnightntwrk/midnight-zk/pull/543)
* The verifier gadget squeezes `theta` after reading the logup multiplicities, as the off-circuit verifier does [#543](https://github.com/midnightntwrk/midnight-zk/pull/543)
* The verifier gadget follows the off-circuit order of the multi-open queries: the phase-1 and phase-2 groups first, then the phase-0 group and the committed instances [#543](https://github.com/midnightntwrk/midnight-zk/pull/543)
* Adapt the verifier gadget to the permutation argument moving into the generic phase groups: the permutation polynomials are read as a phase-0 group, whose commitment comes from the assigned verifying key instead of the proof, the accumulators arrive within the phase-2 group, and the identities look both sets of evaluations up by label. `verifier/permutation.rs` is folded into `verifier/argument.rs`, while the constraint expressions stay in `verifier/expressions/permutation.rs`. Changes the VK of every circuit that uses the verifier gadget [#537](https://github.com/midnightntwrk/midnight-zk/pull/537)
* `InCircuitPCS::fixed_commitment` takes the labels of a whole group and returns the single commitment covering them, instead of one label at a time [#537](https://github.com/midnightntwrk/midnight-zk/pull/537)
* `verifier::fixed_bases` reads the permutation group's commitment from `VerifyingKey::phase0_commitment`, following the removal of `permutation::VerifyingKey` in `midnight-proofs` [#537](https://github.com/midnightntwrk/midnight-zk/pull/537)
* `TranscriptGadget::read_commitment` orders the labels of a group by their `Ord` itself, mirroring the off-circuit `read_commitment`, so `verifier/argument.rs` no longer sorts them before reading. A repeated label panics [#515](https://github.com/midnightntwrk/midnight-zk/pull/515)
* Adapt the verifier gadget to the logup polynomials moving into the generic argument phase groups: read one commitment for the phase-1 group holding every multiplicities polynomial and one for the phase-2 group holding every aggregator, helper and trashcan polynomial, and look each logup evaluation up by label. `verifier/lookup.rs` is folded into `verifier/argument.rs`, while the constraint expressions stay in `verifier/expressions/lookup.rs`. Changes the VK of every circuit that uses the verifier gadget [#515](https://github.com/midnightntwrk/midnight-zk/pull/515)
* Skip the little-endian `u32` byte-length prefix that now frames each commitment group in the proof when parsing it in `TranscriptGadget::read_commitment`. The prefix is not hashed, and the gadget still reads exactly one point per label [#515](https://github.com/midnightntwrk/midnight-zk/pull/515)
* Resolve a query's commitment by matching its `PolynomialLabel` even when the group holds a single polynomial, mirroring the off-circuit change. Only the `Linear` linearization commitment is taken as it is [#515](https://github.com/midnightntwrk/midnight-zk/pull/515)
* Adapt the verifier gadget to the generic argument groups introduced in `midnight-proofs`: read one commitment for the whole trash group instead of one per trashcan, and read the trash challenge in its new earlier position. The internal `verifier/trash.rs` is folded into a new `verifier/argument.rs`. Changes the VK of every circuit that uses the verifier gadget [#513](https://github.com/midnightntwrk/midnight-zk/pull/513)
* Removes the Labelable trait [#491](https://github.com/midnightntwrk/midnight-zk/pull/491)
* Migrate to Rust edition 2024; declare MSRV 1.90. Both are now inherited from the workspace [#508](https://github.com/midnightntwrk/midnight-zk/pull/508)
* `circuit_modeling` derives the commitment byte length from `KZGCommitmentScheme` via `circuit_model_with` instead of hard-coded sizes [#440](https://github.com/midnightntwrk/midnight-zk/pull/440)
* Panic loudly in `from_dual_msm` when a `NoLabel` commitment reaches the MSM layer [#392](https://github.com/midnightntwrk/midnight-zk/pull/392)
* Adapt verifier gadget to single-proof prover API [#375](https://github.com/midnightntwrk/midnight-zk/pull/375)
* Split linearization commitment into non-constant and constant parts, removing the generator point from the MSM [#313](https://github.com/midnightntwrk/midnight-zk/pull/313)
* Make `NB_ARITH_COLS` configurable instead of a compile-time constant [#287](https://github.com/midnightntwrk/midnight-zk/pull/287)
* Support `fewer-point-sets` feature in verifier gadget [#281](https://github.com/midnightntwrk/midnight-zk/pull/281)
* `multi_prepare` now takes a slice instead of `IntoIterator` [#281](https://github.com/midnightntwrk/midnight-zk/pull/281)
* Adapt verifier gadget to new `KZGCommitment` API [#381](https://github.com/midnightntwrk/midnight-zk/pull/381)
* Filter out compile-time identity points in MSM [#256](https://github.com/midnightntwrk/midnight-zk/pull/256)
* Sort point sets deterministically in KZG multiopen for in-circuit verification [#256](https://github.com/midnightntwrk/midnight-zk/pull/256)
* Move advice queries before instance queries in verifier gadget [#256](https://github.com/midnightntwrk/midnight-zk/pull/256)
* Share the `z` and `m` polynomials across all logup instances [#279](https://github.com/midnightntwrk/midnight-zk/pull/279)
* Optimize the vector gadget's `padding_flag` to only check `A`-aligned chunk boundaries [#462](https://github.com/midnightntwrk/midnight-zk/pull/462)
* Replace string-based VK-name keys with `PolynomialLabel`-keyed `fixed_bases` maps throughout the verifier gadget [#430](https://github.com/midnightntwrk/midnight-zk/pull/430)
* `VerifierGadget::assign_vk_as_public_input` and `VerifierGadget::assign_fixed_vk` take a finalized constraint system (e.g. `vk.cs()` or `ConstraintSystem::into_finalized`) and return `Error::Synthesis` if it has selectors. `assign_vk_as_public_input` no longer converts the selectors itself [#546](https://github.com/midnightntwrk/midnight-zk/pull/546)

### Removed
* BREAKING: `verifier::DefaultPCS`. Use `KZGCommitmentScheme<Bls12>` [#634](https://github.com/midnightntwrk/midnight-zk/pull/634)
* BREAKING: `EccInstructions::x_coordinate` and `y_coordinate`. Use `x` and `y` [#619](https://github.com/midnightntwrk/midnight-zk/pull/619)
* BREAKING: `PublicInputInstructions::assign_as_public_input`. Use `assign` followed by `constrain_as_public_input` [#619](https://github.com/midnightntwrk/midnight-zk/pull/619)
* `InCircuitHomomorphicCommitment`, which `InCircuitPCS::AssignedCommitment` no longer requires [#582](https://github.com/midnightntwrk/midnight-zk/pull/582)
* BREAKING: `truncated-challenges` feature. The verifier gadget always truncates the challenges, and `SelfEmulation::ScalarChip` always implements `NativeInstructions` [#580](https://github.com/midnightntwrk/midnight-zk/pull/580)
* `AssignedKZGMultiCommitment::commitment_to_zero`. An empty committed instance can be passed as an empty instance column instead, which is neither committed to nor opened [#569](https://github.com/midnightntwrk/midnight-zk/pull/569)
* `single-h-commitment` feature in the verifier gadget [#560](https://github.com/midnightntwrk/midnight-zk/pull/560)
* `fewer-point-sets` feature in the verifier gadget [#554](https://github.com/midnightntwrk/midnight-zk/pull/554)
* Remove the internal `verifier/permutation.rs` module and its `Committed`/`Evaluated`/`CommonEvaluated` types; the in-circuit permutation argument no longer carries any transcript plumbing of its own [#537](https://github.com/midnightntwrk/midnight-zk/pull/537)
* Remove the internal `verifier/lookup.rs` module and its `Committed`/`Evaluated`/`LookupEvaluated` types; the in-circuit lookup argument no longer carries any transcript plumbing of its own [#515](https://github.com/midnightntwrk/midnight-zk/pull/515)
* Remove `Expression::Challenge` variant and phase-parameterized `Any::Advice`; multi-phase advice columns are no longer supported [#376](https://github.com/midnightntwrk/midnight-zk/pull/376)
* Remove `LabeledPoint`, `fixed_commitment_name`, `perm_commitment_name`, and `vk_name` helpers from the verifier module [#430](https://github.com/midnightntwrk/midnight-zk/pull/430)

## [7.3.0]
### Added
* Added the `is_collapsed` function to [#553](https://github.com/midnightntwrk/midnight-zk/pull/553/)
* Added `EccInstructions::x` and `y`, which take a layouter and, on Weierstrass curves, assert that the point is not the identity; `x_coordinate` and `y_coordinate` are deprecated [#612](https://github.com/midnightntwrk/midnight-zk/issues/612)

### Changed
* `assign_as_public_input` always performs the in-circuit checks of `assign` (affects the VKs of circuits with byte, Jubjub point or BLS12-381 point public inputs) [#598](https://github.com/midnightntwrk/midnight-zk/pull/598)
* `DivisionInstructions::div_rem` and `rem` panic when `divisor * (dividend_bound / divisor + 1)` exceeds the field modulus, in particular when no bound is given; `DivisionInstructions` is deprecated [#606](https://github.com/midnightntwrk/midnight-zk/pull/606)
* In-circuit `as_public_input` outputs a canonical encoding for foreign-field elements and foreign Weierstrass points (including the identity) (affects the VKs of circuits with such public inputs) [#612](https://github.com/midnightntwrk/midnight-zk/issues/612)

### Fixed
* Foreign-field `mul` no longer ignores the multiplying constant when one of the operands is a fixed one [#605](https://github.com/midnightntwrk/midnight-zk/pull/605)
* `div` and `inv` of `AssignedScalarOfNativeCurve` now enforce a non-zero divisor in-circuit and accept non-canonical inputs (affects the VKs of circuits using Jubjub scalar division or inversion) [#603](https://github.com/midnightntwrk/midnight-zk/pull/603)
* `PartialEq` for `AssignedBigUint` no longer treats a limb vector and its proper prefix as equal [#601](https://github.com/midnightntwrk/midnight-zk/pull/601)
* Lower bound of the foreign Edwards addition identity for `sign = -1` (affects the VKs of circuits using foreign Edwards curves) [#609](https://github.com/midnightntwrk/midnight-zk/pull/609)
* In-circuit `as_public_input` of Jubjub scalars encodes the canonical value, as `Instantiable::as_public_input` does (affects the VKs of circuits with Jubjub scalar public inputs) [#611](https://github.com/midnightntwrk/midnight-zk/pull/611)

## [7.2.4]
### Changed
* Make `Instantiable::from_public_inputs` fallible [#485](https://github.com/midnightntwrk/midnight-zk/pull/485)

## [7.2.3]
### Changed
* Require `midnight-proofs` >= 0.8.2 for the verifier per-proof length check [#482](https://github.com/midnightntwrk/midnight-zk/pull/482)

## [7.2.2]
### Fixed
* Fix `InnerValue` for `AssignedScalarOfNativeCurve` [#451](https://github.com/midnightntwrk/midnight-zk/pull/451)

## [7.2.1]
### Fixed
* Bug fix in midnight-curves [#434](https://github.com/midnightntwrk/midnight-zk/pull/434)

## [7.2.0]
### Added
* `Instantiable::from_public_input`: inverse of `as_public_input` for decoding values from their public input representation [#408](https://github.com/midnightntwrk/midnight-zk/pull/408)
* Expose `to_biguint`, `to_canonical_biguint` and `from_biguint` in native Edwards chip [#408](https://github.com/midnightntwrk/midnight-zk/pull/408)

## [7.1.0]
### Changed
* Modify `is_identity` flag encoding in Weierstrass chip: append as a dedicated public input element instead of packing into the first limb [#398](https://github.com/midnightntwrk/midnight-zk/pull/398)

## [7.0.0]

### Added
* Add functions to mark the region of a circuit to be measured for cost modelling [#296](https://github.com/midnightntwrk/midnight-zk/pull/296)
* Add `resolve_fixed_bases` to `Msm`, `AssignedMsm`, `Accumulator` and `AssignedAccumulator` [#302](https://github.com/midnightntwrk/midnight-zk/pull/302)
* Expose `fixed_base_names`, `fixed_commitment_name` and `perm_commitment_name` helper functions [#302](https://github.com/midnightntwrk/midnight-zk/pull/302)
* Fix redundant explicit intra-doc links in `parsing::scanner::substring` [#311](https://github.com/midnightntwrk/midnight-zk/pull/311)
* Add `assign_without_subgroup_check` to `EccInstructions` and `SelfEmulation` traits [#284](https://github.com/midnightntwrk/midnight-zk/pull/284)
* Add Curve25519 [#181](https://github.com/midnightntwrk/midnight-zk/pull/181)
* Expose helper functions directly in `verifier_gadget` [#227](https://github.com/midnightntwrk/midnight-zk/pull/227)
* `CircuitField` refactor: remove helpers, add `ScalarField` in `CircuitCurve` [#201](https://github.com/midnightntwrk/midnight-zk/pull/201)
* Add method to assign a verifying key as a constant [#202](https://github.com/midnightntwrk/midnight-zk/pull/202)
* RIPEMD160 chip [#156](https://github.com/midnightntwrk/midnight-zk/pull/156)
* `CircuitField` refactor: remove helpers, add `ScalarExt` in `CircuitCurve` [#201](https://github.com/midnightntwrk/midnight-zk/pull/201)
* Support non-fixed input commitments in verifier gadget [#212](https://github.com/midnightntwrk/midnight-zk/pull/212)
* Add BN poseidon constants [#222](https://github.com/midnightntwrk/midnight-zk/pull/222)
* Add `CircuitField` implementations for `k256::Fp` and `k256::Fq` [#192](https://github.com/midnightntwrk/midnight-zk/pull/192)
* Add `square`, `mod_square` operations in `BigUintGadget` [#259](https://github.com/midnightntwrk/midnight-zk/pull/259)
* Add `PartialEq` impl for `AssignedBigUint` [#259](https://github.com/midnightntwrk/midnight-zk/pull/259)
* Update READMEs and add badges [#261](https://github.com/midnightntwrk/midnight-zk/pull/261)
* Implementation of substring checks [#229](https://github.com/midnightntwrk/midnight-zk/pull/229)
* Foreign arithmetic over twisted Edwards curves [#241](https://github.com/midnightntwrk/midnight-zk/pull/241)
* Custom gate for foreign point addition over twisted Edwards curves [#242](https://github.com/midnightntwrk/midnight-zk/pull/242)
* Add `p256` as curve dependency [#269](https://github.com/midnightntwrk/midnight-zk/pull/269)
* Add emulations of base/scalar fields of `p256` over `bls12-381` scalar field [#270](https://github.com/midnightntwrk/midnight-zk/pull/270)
* add MSMCompletenessFluke error [#277](https://github.com/midnightntwrk/midnight-zk/pull/277)
* Scanner chip: dynamic regex support and lazy automaton loading [#232](https://github.com/midnightntwrk/midnight-zk/pull/232)
* Scanner chip: ICAO 9303 TD3 DG1 passport parser [#233](https://github.com/midnightntwrk/midnight-zk/pull/233)
* Add implementation of `p256` as foreign Weierstrass chip [#291](https://github.com/midnightntwrk/midnight-zk/pull/291)
* Scanner chip: parallel lookups [#234](https://github.com/midnightntwrk/midnight-zk/pull/234)
* Example for in-circuit verification of Ed25519 signatures [#310](https://github.com/midnightntwrk/midnight-zk/pull/310)
* Implement `AssertionInstructions`, `EqualityInstructions`, `ZeroInstructions`, `ControlFlowInstructions` and `ArithInstructions` for `AssignedScalarOfNativeCurve` on `EccChip` [#383](https://github.com/midnightntwrk/midnight-zk/pull/383)

### Changed
* Reorganize foreign ECC gates into `weierstrass/` and `edwards/` subdirectories [#298](https://github.com/midnightntwrk/midnight-zk/pull/298)
* Filter out compile-time identity points in MSM [#256](https://github.com/midnightntwrk/midnight-zk/pull/256)
* Sort point sets deterministically in KZG multiopen for in-circuit verification [#256](https://github.com/midnightntwrk/midnight-zk/pull/256)
* Move advice queries before instance queries in verifier gadget [#256](https://github.com/midnightntwrk/midnight-zk/pull/256)
* Optimize assignment of collapsed accumulators [#253](https://github.com/midnightntwrk/midnight-zk/pull/253)
* Share MSM randomness across all MSMs in foreign ECC chip [#253](https://github.com/midnightntwrk/midnight-zk/pull/253)
* Optimize foreign-field range-check bounds [#251](https://github.com/midnightntwrk/midnight-zk/pull/251)
* Batch foreign field limbs when constraining as public inputs [#235](https://github.com/midnightntwrk/midnight-zk/pull/235)
* Refactor of the automaton chip, now called scanner chip [#240](https://github.com/midnightntwrk/midnight-zk/pull/240)
* Optimize `msm_by_bounded_scalars` in foreign ECC chip [#227](https://github.com/midnightntwrk/midnight-zk/pull/227)
* Make handling of fixed_bases more robust in verifier gadget [#212](https://github.com/midnightntwrk/midnight-zk/pull/212)
* Change nr of bits to represent JubJub scalar field modulus from 255 -> 252 [#179](https://github.com/midnightntwrk/midnight-zk/pull/179)
* Adapt Poseidon variable length hash to agree with its CPU version [#162](https://github.com/midnightntwrk/midnight-zk/pull/162)
* Refactor `hash` and `varhash` tests [#162](https://github.com/midnightntwrk/midnight-zk/pull/162)
* Add explicit subgroup membership guarantees for `AssignedNativePoint` [#175](https://github.com/midnightntwrk/midnight-zk/pull/175)
* Add methods to access zeta values in  `CircuitCurve` [#186](https://github.com/midnightntwrk/midnight-zk/pull/186)
* Remove zeta consti in  `CircuitCurve` [#186](https://github.com/midnightntwrk/midnight-zk/pull/186)
* Uniform input sizes for hash cost-model [#183](https://github.com/midnightntwrk/midnight-zk/pull/183)
* Updated Rust toolchain to 1.90.0 [#210](https://github.com/midnightntwrk/midnight-zk/pull/210)
* CircuitField fixes [#214](https://github.com/midnightntwrk/midnight-zk/pull/214)
* Replace native `secp256k1` types with `k256` [#192](https://github.com/midnightntwrk/midnight-zk/pull/192)
* `CircuitField::modulus()` computed from field arith instead of parsing `PrimeField::MODULUS` [#192](https://github.com/midnightntwrk/midnight-zk/pull/192)
* Fix `from_bytes_le` [#226](https://github.com/midnightntwrk/midnight-zk/pull/226)
* Optimize `mul` operation in `BigUintGadget` [#259](https://github.com/midnightntwrk/midnight-zk/pull/259)
* Optimize `linear_combination` in `NativeChip` [#260](https://github.com/midnightntwrk/midnight-zk/pull/260)
* Optimize `mul` and `square` in `BigUintGadget` with `F::add_and_mul` [#260](https://github.com/midnightntwrk/midnight-zk/pull/260)
* Adapt `foreign_params_gen.py` to general Weierstrass equations [#282](https://github.com/midnightntwrk/midnight-zk/pull/282)
* Fix `assigned_to_le` functions in field chip [#303](https://github.com/midnightntwrk/midnight-zk/pull/303)
* Add `from/to_canonical_compressed_bytes` to foreign Edwards chip [#354](https://github.com/midnightntwrk/midnight-zk/pull/354)
* `FromScratch::configure_from_scratch` now takes shared `advice_columns` and `fixed_columns` pools [#306](https://github.com/midnightntwrk/midnight-zk/pull/306)
* Optimize foreign Edwards MSM: windowed scalar multiplication and improved point addition [#305](https://github.com/midnightntwrk/midnight-zk/pull/305)
* Refactoring static specs to handle more identity-related examples [#330](https://github.com/midnightntwrk/midnight-zk/pull/330)
* Boxing assigned vectors to assign overflows [#331](https://github.com/midnightntwrk/midnight-zk/pull/331)
* Variable length automata and substring checks [#332](https://github.com/midnightntwrk/midnight-zk/pull/332)

### Fixed
* Fix `assign_without_subgroup_check` in Edwards chip to assert the point is on the curve [#298](https://github.com/midnightntwrk/midnight-zk/pull/298)
* Revisit specification of `from_xy` and `coordinates()` in `CircuitCurve` and update implementations accordingly [#298](https://github.com/midnightntwrk/midnight-zk/pull/298)

### Removed
* Move external implementations to zk-stdlib [#178](https://github.com/midnightntwrk/midnight-zk/pull/178)
* Remove native `secp256k1` `CircuitCurve` and `WeierstrassCurve` implementations [#216](https://github.com/midnightntwrk/midnight-zk/pull/216)

## [6.1.0]

### Changed
* `ForeignEccChip::new` samples the windowed-MSM blinding point at construction time [#307](https://github.com/midnightntwrk/midnight-zk/pull/307)

## [6.0.0] - 18-12-2025
### Added
* SHA512 chip [#96](https://github.com/midnightntwrk/midnight-zk/pull/96)
* Introduce `is_not_equal` and `is_not_equal_to_fixed` [#130](https://github.com/midnightntwrk/midnight-zk/pull/130)
* Add `to_bytes` and `from_bytes` for `BigUint` [#136](https://github.com/midnightntwrk/midnight-zk/pull/136)
* Blind limbs of quotient polynomial and ensure ZK [#161](https://github.com/midnightntwrk/midnight-zk/pull/161)
* Adds support for external crates Keccak and Blake2b [#135](https://github.com/midnightntwrk/midnight-zk/pull/135)

### Changed
* Optimize `bigint_to_fe` [#115](https://github.com/midnightntwrk/midnight-zk/pull/115)
* Fix `is_equal` and `is_equal_to_fixed` in `native_chip` [#117](https://github.com/midnightntwrk/midnight-zk/pull/117)
* Address feedback from ZK Sec audit 3 [#125](https://github.com/midnightntwrk/midnight-zk/pull/125)
* Rename `ScalarVar` => `AssignedScalarOfNativeCurve` [#120](https://github.com/midnightntwrk/midnight-zk/pull/120)
* Made bench_macros and criterion dev dependencies [#134](https://github.com/midnightntwrk/midnight-zk/pull/134)
* Optimize `assigned_to_le_bits` in `NativeGadget` [#131](https://github.com/midnightntwrk/midnight-zk/pull/131)
* Bn256 curves emulation parameters feature-gated under "dev-curves" [#139](https://github.com/midnightntwrk/midnight-zk/pull/139)

### Removed
* Halo2curves dependency [#139](https://github.com/midnightntwrk/midnight-zk/pull/139)
* Pasta curves emulation parameters [#139](https://github.com/midnightntwrk/midnight-zk/pull/139)
* Move `compact_std_lib` to a new crate [#155](https://github.com/midnightntwrk/midnight-zk/pull/155)*

## [5.0.1] - 19-09-2025
### Added

### Changed
* Rerun goldenfiles after fix on min_k [#114](https://github.com/midnightntwrk/midnight-zk/pull/114)

### Removed

## [5.0.0] - 19-09-2025
### Added
* Add CommittedInstanceInstructions [#63](https://github.com/midnightntwrk/midnight-zk/pull/63)
* Add goldenfiles with examples cost-model [#89](https://github.com/midnightntwrk/midnight-zk/pull/89)
* New SHA256 chip [#39](https://github.com/midnightntwrk/midnight-zk/pull/39)
* Variable-length SHA256 gadget [#98](https://github.com/midnightntwrk/midnight-zk/pull/98)
* Add Schnorr signature example [#55](https://github.com/midnightntwrk/midnight-zk/pull/55)
* Feature to run internal benchmarks [#93](https://github.com/midnightntwrk/midnight-zk/pull/93)
* Add function to return number of points involved in a proof [#102](https://github.com/midnightntwrk/midnight-zk/pull/102)
* Cache of range-checked cells in native_gadget [#109](https://github.com/midnightntwrk/midnight-zk/pull/109)
* Add crendential enrollment proof [#81](https://github.com/midnightntwrk/midnight-zk/pull/81)

### Changed
* Refactored crate to prepare for edition 2024.
* Zswap example was moved to a benchmark [#46](https://github.com/midnightntwrk/midnight-zk/pull/46)
* Poseidon `full_round` custom ids now have degree 4 (instead of 6) [#44](https://github.com/midnightntwrk/midnight-zk/pull/44)
* Rebase to new API for custom constraints [#53](https://github.com/midnightntwrk/midnight-zk/pull/53)
* Reduce poseidon identities degree to 5 with an additive selector [#59](https://github.com/midnightntwrk/midnight-zk/pull/59)
* Updated bincode to v2.0.0 - This is a breaking change [#82](https://github.com/midnightntwrk/midnight-zk/pull/82)
* Adapted in-circuit verifier to changes of off-circuit counterpart [#76](https://github.com/midnightntwrk/midnight-zk/pull/76)
* Clarified the default directory to download SRS [#95](https://github.com/midnightntwrk/midnight-zk/pull/95)
* Load only necessary bit_lens in pow2range_chip [#90](https://github.com/midnightntwrk/midnight-zk/pull/90)
* Reduce degree of foreign/ecc_chip lookup from 6 to 5 [#91](https://github.com/midnightntwrk/midnight-zk/pull/91)
* Optimize `cond_swap` via an extra arith identity [#103](https://github.com/midnightntwrk/midnight-zk/pull/103)
* Optimisation of Automaton configuration and serialisation of the parsing library [#73](https://github.com/midnightntwrk/midnight-zk/pull/73)
* Rebase to new cost-model with improved K computation [#104](https://github.com/midnightntwrk/midnight-zk/pull/104)
* Explicitly used Apache license for crate [#107](https://github.com/midnightntwrk/midnight-zk/pull/107)
* Compute optimal `max_bit_len` in `compact_std_lib` [#106](https://github.com/midnightntwrk/midnight-zk/pull/106)
* Rename `ScalarVar` -> `AssignedScalarOfNativeCurve` [#120](https://github.com/midnightntwrk/midnight-zk/pull/120)


### Removed


## [4.0.0] - 18-07-2025

### Added
* Add Url-Safe Base64 support [#540](https://github.com/midnightntwrk/midnight-circuits/pull/540)
* verifier: TranscriptGadget [#545](https://github.com/midnightntwrk/midnight-circuits/pull/545)
* verifier: MSMs & Acc module [#550](https://github.com/midnightntwrk/midnight-circuits/pull/550)
* verifier: KZG multiopen module [#552](https://github.com/midnightntwrk/midnight-circuits/pull/552)
* Add Base64Instructions trait [#556](https://github.com/midnightntwrk/midnight-circuits/pull/556)
* verifier: permutation & lookup & vanishing modules [#554](https://github.com/midnightntwrk/midnight-circuits/pull/554)
* verifier: Verifier Gadget [#558](https://github.com/midnightntwrk/midnight-circuits/pull/558)
* Adds automaton-based parsing circuit [#547](https://github.com/midnightntwrk/midnight-circuits/pull/547)
* Add VectorInstructions, Base64VarInstructions and Vectorizable traits [#568](https://github.com/input-output-hk/midnight-circuits/pull/568)
* IVC example [#564](https://github.com/midnightntwrk/midnight-circuits/pull/564)
* Instance commitments [#572](https://github.com/midnightntwrk/midnight-circuits/pull/572)
* Adds support for multiple hard-coded automata in a single configurated circuit [#569](https://github.com/midnightntwrk/midnight-circuits/pull/569)
* EqualityInstructions & AssertionInstructions implementation for AssignedVectors [#574](https://github.com/midnightntwrk/midnight-circuits/pull/574)
* DivisionInstructions [#574](https://github.com/midnightntwrk/midnight-circuits/pull/574)
* Add Base64Vec intialization instruction + fix alignment bug [#20](https://github.com/midnightntwrk/midnight-zk/pull/20)
* Add a deserialisation function that does not need to know the relation [#18](https://github.com/midnightntwrk/midnight-zk/pull/18/commits/973467fecd6c31c6b57d06c89dfa0c7dd00bef2b)
* Add `trim_beginning` in `VectorInstructions` [#19](https://github.com/midnightntwrk/midnight-zk/pull/19)
* Expose `VectorInstructions` in `ZkstdLib` [#19](https://github.com/midnightntwrk/midnight-zk/pull/19)
* Extra functions in `verifier` for the light aggregator [#25](https://github.com/midnightntwrk/midnight-zk/pull/25)
* Add `VectorGadget` [#28](https://github.com/midnightntwrk/midnight-zk/pull/28)
* Adds input extraction feature to the automaton chip [#16](https://github.com/midnightntwrk/midnight-zk/pull/16)
* Expose automaton chip and JWT parsing in std_lib [#30](https://github.com/midnightntwrk/midnight-zk/pull/30)

### Changed
* Increase # of pow2range cols in json_verification example [#58](https://github.com/midnightntwrk/midnight-zk/pull/58)
* Add additional identities to gates in `edwards_chip`such that max degree is 5 [#49](https://github.com/midnightntwrk/midnight-zk/pull/49)
* Modify `pow2range` chip: make number of parallel lookups variable [#38](https://github.com/midnightntwrk/midnight-zk/pull/38)
* Add holder key check on credential example [#542](https://github.com/midnightntwrk/midnight-circuits/pull/542)
* Normalize after various foreign field ops if bound limit is close [#546](https://github.com/midnightntwrk/midnight-circuits/pull/546)
* Fix optimized `assign_many` from `NativeChip` [#551](https://github.com/midnightntwrk/midnight-circuits/pull/551)
* Fix issue on Base64Chip raised by zkSecurity [#549](https://github.com/midnightntwrk/midnight-circuits/pull/549)
* Representation of VK - we now add a version to the serialisation. This is a breaking change [#562](https://github.com/midnightntwrk/midnight-circuits/pull/562)
* verifier: verifier gadget handles h commitments as in the good old days (with the homomorphic property) [#565](https://github.com/midnightntwrk/midnight-circuits/pull/565)
* Optimize `assign_many` for `AssignedBit` and `AssignedByte` in `NativeGadget` [#561](https://github.com/midnightntwrk/midnight-circuits/pull/561)
* Improve readability and efficiency of Poseidon after audit's remarks [#557](https://github.com/midnightntwrk/midnight-circuits/pull/557)
* Change PoseidonChip dependency (from NativeGadget to NativeChip) [#12](https://github.com/midnightntwrk/midnight-zk/pull/12)
* ZkStdLib API is not generic on the hash function for Fiat-Shamir [#13](https://github.com/midnightntwrk/midnight-zk/pull/13)
* Fix minor issue with is_id flag in Fiat-Shamir with foreign points [#15](https://github.com/midnightntwrk/midnight-zk/pull/15)
* Generalized VerifierGadget with a new `SelfEmulation` trait [#24](https://github.com/midnightntwrk/midnight-zk/pull/24)
* Clean up identities with & instead of clones [#52](https://github.com/midnightntwrk/midnight-zk/pull/52)
* Fixed completeness bug in NativeGadget's `sgn0` [#26](https://github.com/midnightntwrk/midnight-zk/pull/26)
* Optimize `sgn0` [#27](https://github.com/midnightntwrk/midnight-zk/pull/27)
* Make `check_vk` tests optional (for speeding up CI) [#31](https://github.com/midnightntwrk/midnight-zk/pull/31)
* Update dependency names [#32](https://github.com/midnightntwrk/midnight-zk/pull/32)
* Fix versions of crates in monorepo [#33](https://github.com/midnightntwrk/midnight-zk/pull/33)
* Change transcript ends up empty in `compact_std_lib` verification functions [#34](https://github.com/midnightntwrk/midnight-zk/pull/34)
* Optimize `compact_std_lib::batch_very` [#34](https://github.com/midnightntwrk/midnight-zk/pull/34)

### Removed
* Bit and Byte off-circuit types [#548](https://github.com/midnightntwrk/midnight-circuits/pull/548)

## [3.0.0] - 06-03-2025

### Added
* SageMath script for `field_to_weierstrass` and drawing the distribution of points as outputs of map_to_jubjub [#490](https://github.com/midnightntwrk/midnight-circuits/pull/490)
* Export halo2curves and halo2_proofs [#492](https://github.com/midnightntwrk/midnight-circuits/pull/492)
* Introduce `SRS_DIR` env variable [#487](https://github.com/midnightntwrk/midnight-circuits/pull/487)
* Midnight keys types (with read and write functions) [#499](https://github.com/midnightntwrk/midnight-circuits/pull/499)
* ParserGadget [#501](https://github.com/midnightntwrk/midnight-circuits/pull/501)
* Various emulation params for BN254 [#504](https://github.com/midnightntwrk/midnight-circuits/pull/504)
* Data type operations for ParserGadget [#503](https://github.com/midnightntwrk/midnight-circuits/pull/503)
* Zswap-output example [#505](https://github.com/midnightntwrk/midnight-circuits/pull/505)
* Add new function `downsize_srs_for_relation` [#514](https://github.com/midnightntwrk/midnight-circuits/pull/514)
* Support for more date formats in ParserGadget [#511](https://github.com/midnightntwrk/midnight-circuits/pull/511)
* Add Base64Chip and ParserGadget to ZkStdLib [#513](https://github.com/midnightntwrk/midnight-circuits/pull/513)
* Implement `WeierstrassCurve` for BN254 [#523](https://github.com/midnightntwrk/midnight-circuits/pull/523)
* New implementation of Poseidon (introduced in [#498](https://github.com/midnightntwrk/midnight-circuits/pull/498), now replacing the previous one) [#521](https://github.com/midnightntwrk/midnight-circuits/pull/521)
* `cargo bench` now runs Poseidon's cpu benchmarks
* Introduce `add_constants` [#527](https://github.com/midnightntwrk/midnight-circuits/pull/527)
* Expose `ControlFlowInstructions` in compact_std_lib [#537](https://github.com/midnightntwrk/midnight-circuits/pull/537)

### Changed
* Fix issues raised on `sha256/table16` by zkSecurity [#522](https://github.com/midnightntwrk/midnight-circuits/pull/522)
* Fix issues raised on `sha256/table11` by zkSecurity [#508](https://github.com/midnightntwrk/midnight-circuits/pull/508)
* Make `fe_to_le_bits` variable length (optimization) [#485](https://github.com/midnightntwrk/midnight-circuits/pull/485)
* Configurable ZkStdLib [#488](https://github.com/midnightntwrk/midnight-circuits/pull/488)
* Fix issues raised on FFA by zkSecurity [#489](https://github.com/midnightntwrk/midnight-circuits/pull/489)
* Optimize `sgn0` for native gadget [#491](https://github.com/midnightntwrk/midnight-circuits/pull/491)
* CompactStdLib api (change verify_proof output type)
* Add explicit randomness to `prove` in compact_std_lib [#496](https://github.com/midnightntwrk/midnight-circuits/pull/496)
* Add self to `k` and `used_gadgets` of `Relation` [#496](https://github.com/midnightntwrk/midnight-circuits/pull/496)
* Change `hash_to_curve` input type to slice [#496](https://github.com/midnightntwrk/midnight-circuits/pull/496)
* Change input type of `verify` and `batch_verify` to take `ParamsVerifierKZG` instead of `ParamsKZG` [#497](https://github.com/midnightntwrk/midnight-circuits/pull/497)
* Serialize `Relation` in prover keys [#500](https://github.com/midnightntwrk/midnight-circuits/pull/500)
* Fix issue with number of PIs (verification now fails if the number of PIs differs from the one declared during "synthesize") [#506](https://github.com/midnightntwrk/midnight-circuits/pull/506)
* Update `check_vk` to account for the whole `MidnightVK` and not just its halo2 component [#507](https://github.com/midnightntwrk/midnight-circuits/pull/507)
* Add warning on `assign_as_public_input` [#515](https://github.com/midnightntwrk/midnight-circuits/pull/515)
* Change to the new Halo2 version ([#502](https://github.com/midnightntwrk/midnight-circuits/pull/502), [516](https://github.com/midnightntwrk/midnight-circuits/pull/516), [517](https://github.com/midnightntwrk/midnight-circuits/pull/517))
* The check on consistent VKs is now run with `cargo test` [#509](https://github.com/midnightntwrk/midnight-circuits/pull/509)
* Made proof generation return Result instead of panic if generations fails [#525](https://github.com/midnightntwrk/midnight-circuits/pull/525)
* Poseidon upgraded to 60 rounds, and S-boxes a different input cell during partial rounds [#521](https://github.com/midnightntwrk/midnight-circuits/pull/521), [#526](https://github.com/midnightntwrk/midnight-circuits/pull/526)
* Add property checks in Atala credential example [#518](https://github.com/midnightntwrk/midnight-circuits/pull/518)
* Remove big_machine examples [#527](https://github.com/midnightntwrk/midnight-circuits/pull/527)
* Optimize jubjub addition and doubling [#529](https://github.com/midnightntwrk/midnight-circuits/pull/529)
* Remove `AssignedBoundedBigUint` [#536](https://github.com/midnightntwrk/midnight-circuits/pull/536)
* Update Checkmark yaml [#535](https://github.com/midnightntwrk/midnight-circuits/pull/535)
* Add AssignedVector type [#531](https://github.com/midnightntwrk/midnight-circuits/pull/531)
* Add variable-length hashing in PoseidonChip [#531](https://github.com/midnightntwrk/midnight-circuits/pull/531)


### Removed
* Remove Spoonge instructions for SHA [#528](https://github.com/midnightntwrk/midnight-circuits/pull/528)

## [2.0.0] - 18-11-2024

### Added
* SageMath script for generating hash to Jubjub params [#452](https://github.com/midnightntwrk/midnight-circuits/pull/452)
* Suite for Hash to twisted Edwards curves [#419](https://github.com/midnightntwrk/midnight-circuits/pull/419)
* Edwards ECC chip [#419](https://github.com/midnightntwrk/midnight-circuits/pull/419)
* Public input interface [#404](https://github.com/midnightntwrk/midnight-circuits/pull/404),
  [#408](https://github.com/midnightntwrk/midnight-circuits/pull/408)
  [#410](https://github.com/midnightntwrk/midnight-circuits/pull/410)
* Set membership/non-membership proof [#403](https://github.com/midnightntwrk/midnight-circuits/pull/403)[#413](https://github.com/midnightntwrk/midnight-circuits/pull/413)
* Hardcoded VKs for checking circuit breaking changes [#407](https://github.com/midnightntwrk/midnight-circuits/pull/407)
* add `square` and `pow` (by constants) to `ArithmeticInstructions` with blanket implementations [#411](https://github.com/midnightntwrk/midnight-circuits/pull/411).
* implement `PartialEq`, `Eq` and `Hash` for assigned types.
* Self-emulation params for Blstrs
* Introduce `msm_by_bounded_scalars` [#418](https://github.com/midnightntwrk/midnight-circuits/pull/418).
* Emulation params for Pluto over BLS12-381 [#424](https://github.com/midnightntwrk/midnight-circuits/pull/424).
* Emulation params for Secp over blstrs [#428](https://github.com/midnightntwrk/midnight-circuits/pull/428)
* Moved poseidon from halo2 to midnight-circuits [#428](https://github.com/midnightntwrk/midnight-circuits/pull/428)
* JSON verification example [#436](https://github.com/midnightntwrk/midnight-circuits/pull/436).
* Added poseidon interface and implemented it for SHA [#438](https://github.com/midnightntwrk/midnight-circuits/pull/438)
* Examples are now run with Filecoin's SRS [#444](https://github.com/midnightntwrk/midnight-circuits/pull/444)
* Base64 encoded JSON verification example [#450](https://github.com/midnightntwrk/midnight-circuits/pull/450).
* Check static VKs on PRs [#451](https://github.com/midnightntwrk/midnight-circuits/pull/451)
* BigUintGadget (for RSA) [#453](https://github.com/midnightntwrk/midnight-circuits/pull/453)
* Checkmarkx to CI [#457](https://github.com/midnightntwrk/midnight-circuits/pull/457)
* Add map gadget to ZkStdLib [#460](https://github.com/midnightntwrk/midnight-circuits/pull/460)
* Commit "assets" directory via .gitignore [#465](https://github.com/midnightntwrk/midnight-circuits/pull/465)
* ecc/mul_by_constant [#469](https://github.com/midnightntwrk/midnight-circuits/pull/469)
* Secp256k1 to compact_std_lib [#475](https://github.com/midnightntwrk/midnight-circuits/pull/475)
* Implement PublicInputInstructions for ScalarVar [#477](https://github.com/midnightntwrk/midnight-circuits/pull/477)
* Generic tests for PublicInputInstructions [#481](https://github.com/midnightntwrk/midnight-circuits/pull/481)

### Changed
* Generalize typesystem of HTC over EccInstructions [#406](https://github.com/midnightntwrk/midnight-circuits/pull/406)
* Foreign-field MSM now supports identity points as bases [#414](https://github.com/midnightntwrk/midnight-circuits/pull/414)
* Optimize foreign-field MSMs (compare scalars to fixed-one) [#416](https://github.com/midnightntwrk/midnight-circuits/pull/416)
* Minor change on debug_assert [#417](https://github.com/midnightntwrk/midnight-circuits/pull/417)
* Fix issue on order of cached bases and scalars in foreign MSM [#422](https://github.com/midnightntwrk/midnight-circuits/pull/422)
* Added a lint for unused assigned variables [#425](https://github.com/midnightntwrk/midnight-circuits/pull/425)
* Midnight lib now can only be called with an inner Edwards curve [#428](https://github.com/midnightntwrk/midnight-circuits/pull/428)
* Examples run with BLS12-381 curve [#428](https://github.com/midnightntwrk/midnight-circuits/pull/428)
* Hash interface changes (takes and returns assigned bytes) [#431](https://github.com/midnightntwrk/midnight-circuits/pull/431)
* New PoseidonGadget implementing the recently added SpongeInstructions and HashInstructions [#440](https://github.com/midnightntwrk/midnight-circuits/pull/440)
* Visibility of circuit operation add_and_mul
* Refactor HTC, it is now generic w.r.t. the ecc chip and the hashing chip (this includes non-native EC and any hashing beyond Poseidon) [#435](https://github.com/midnightntwrk/midnight-circuits/pull/435)
* Jubjub was hard-coded in midnight_lib [#442](https://github.com/midnightntwrk/midnight-circuits/pull/442)
* Refactor CircuitLib (include Witness and Instance) [#443](https://github.com/midnightntwrk/midnight-circuits/pull/443)
* Exports of the library, and naming of the std_lib [#446](https://github.com/midnightntwrk/midnight-circuits/pull/446)
* Rename EccPoint -> AssignedNativePoint + pass on Edwards Chip.
* Remove CurveAffine from EC operations. [#456](https://github.com/midnightntwrk/midnight-circuits/pull/456)
* Bound for `BoundedElement` changed to `F::NUM_BITS - 2` [#454](https://github.com/midnightntwrk/midnight-circuits/pull/454)
* Ensure that assigned points are part of the JubJub subgroup [#458](https://github.com/midnightntwrk/midnight-circuits/pull/458)
* Extend `BigUintGadget`, implement most traits [#463](https://github.com/midnightntwrk/midnight-circuits/pull/463)
* Fixed multi-thread issues with goldenfiles [#473](https://github.com/midnightntwrk/midnight-circuits/pull/473)
* Bumped blstrs and halo2 dependencies [#472](https://github.com/midnightntwrk/midnight-circuits/pull/472)
* Do not use FromScratch in doc tests [#478](https://github.com/midnightntwrk/midnight-circuits/pull/478)
* Simplify Pow2Range configure [#479](https://github.com/midnightntwrk/midnight-circuits/pull/479)
* Implement ControlFlowInstructions for AssignedByte [#493](https://github.com/midnightntwrk/midnight-circuits/pull/493)
* Add Base64 Chip [#493](https://github.com/midnightntwrk/midnight-circuits/pull/493)

### Removed
* Existing ECC chip [#428](https://github.com/midnightntwrk/midnight-circuits/pull/428)
* Existing Hash to curve [#428](https://github.com/midnightntwrk/midnight-circuits/pull/428)
* Support for Pleris [#462](https://github.com/midnightntwrk/midnight-circuits/pull/462)
* Batching of PI in FieldChip [#474](https://github.com/midnightntwrk/midnight-circuits/pull/474)

## [1.0.0] - 13-08-2024

First release of the library
