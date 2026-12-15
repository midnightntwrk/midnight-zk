// This file is part of MIDNIGHT-ZK.
// Copyright (C) 2025 Midnight Foundation
// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// You may not use this file except in compliance with the License.
// You may obtain a copy of the License at
// http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Static automaton parsing via a fixed lookup table.
//!
//! # Overview
//!
//! An automaton is a regular expression compiled into a transition system (see
//! [`super::regex`]). Each transition is a tuple
//! `(source_state, input_byte, output, target_state)`.
//!
//! The full transition table for all configured automata is loaded once as a
//! fixed lookup table (see [`ScannerChip::load_automata_table`]). It has the
//! following structure:
//!
//! ```text
//! source   letter   output   target
//! s1     | i1     | o1     | t1      <-- regular transitions
//! s2     | i2     | o2     | t2
//! ..     | ..     | ..     | ..
//! sn     | in     | on     | tn
//! f1     | 256    | 0      | 0       <-- final-state markers
//! f2     | 256    | 0      | 0
//! ```
//!
//! Final states are encoded as dummy transitions labelled with the invalid
//! byte 256 (= `ALPHABET_MAX_SIZE`), pointing to state 0 with output 0.
//! Since input bytes are range-checked to `[0, 255]`, these transitions can
//! only be triggered explicitly by [`ScannerChip::assert_final_state`].
//!
//! State 0 is reserved: all automaton states are offset by 1 during
//! construction so that 0 is never a reachable state. This ensures that the
//! dummy row `(0, 0, 0, 0)` (needed for unused lookup rows) never collides
//! with a real transition.
//!
//! # Parsing in circuit
//!
//! [`ScannerChip::parse`] verifies that a byte sequence matches a given
//! automaton. In circuit, this looks like:
//!
//! ```text
//! state | letter | output
//! ------+--------+-------
//! s1    | 'h'    | o1       <-- each row is looked up in the transition table.
//! s2    | 'e'    | o2           Here: (s1, 'h', o1, s1) ∈ Table
//! s3    | 'l'    | o3
//! s4    | 'l'    | o4
//! s5    | 'o'    | o5
//! s6    | 256    | 0        <-- final-state check (`assert_final_state`).
//! 0     |        |
//! ```
//!
//! Each row enables the automaton selector, which triggers a lookup of
//! `(state, letter, output, next_state)` into the fixed transition table.
//! The last two rows assert that the final state is accepting, by looking up
//! the dummy final-state transition `(s_final, 256, 0, 0)`.
//!
//! The function returns the outputs, which can be used to extract information
//! about which characters matched which parts of the regex, or more generally,
//! perform computations on the input.
//!
//! # Parallelisation
//!
//! The automaton lookup is batched: `AUTOMATON_PARALLELISM` transitions are
//! checked per row, each using `NB_AUTOMATON_COLS` (= 3) advice columns.
//! Transitions chain within a row: batch *k*'s target state is stored in
//! batch *k+1*'s source column (same row), and the last batch's target is
//! the first batch's source on the next row. This reduces the number of
//! rows by a factor of `AUTOMATON_PARALLELISM`.
//!
//! ```text
//! AUTOMATON_PARALLELISM = 2, NB_AUTOMATON_COLS = 3
//!
//!         batch 0               batch 1
//!   src | letter | output   src | letter | output
//!   ----+--------+-------   ----+--------+-------
//!   s0  |  'h'   |  o0      s1  |  'e'   |  o1      <- row 0, 2 transitions
//!   s2  |  'l'   |  o2      s3  |  'l'   |  o3      <- row 1, 2 transitions
//!   s4  |  'o'   |  o4      s5  |  256   |  0       <- row 2, transition + final check
//!   0   |        |                                   <- padding
//! ```
//!
//! Batch 0's target is read from batch 1's source column (same row).
//! Batch 1's target (last batch) is read from batch 0's source column
//! (next row). Unused batch slots default to `(0, 0, 0, 0)`, which
//! matches the dummy transition in the table.

use midnight_proofs::{
    circuit::{Layouter, Region, Value},
    plonk::Error,
};

use super::{
    ALPHABET_MAX_SIZE, AUTOMATON_PARALLELISM, NB_AUTOMATON_COLS, NativeAutomaton, ScannerChip,
    varlen::ScannerVec,
};
use crate::{
    CircuitField,
    field::{AssignNative, AssignedNative},
    instructions::AssignmentInstructions,
    parsing::scanner::AutomatonParser,
    types::AssignedByte,
    vec::AssignedVector,
};

impl<F> NativeAutomaton<F>
where
    F: CircuitField + Ord,
{
    /// Computes a transition off-circuit: given the current state and a letter,
    /// returns `(target, output)`.
    fn next_transition(
        &self,
        state: &AssignedNative<F>,
        letter: &AssignedNative<F>,
    ) -> Result<(Value<F>, Value<F>), Error> {
        let target_opt = state.value().zip(letter.value()).map(|(s, l)| self.get_transition(s, l));
        target_opt.error_if_known_and(|o| o.is_none())?;
        let target = target_opt.map(|o| o.unwrap());
        Ok((target.map(|t| t.0), target.map(|t| t.1)))
    }
}

impl<F> ScannerChip<F>
where
    F: CircuitField + Ord,
{
    /// Verifies that an input matches the regular expression represented by the
    /// given automaton, using parallel lookups
    /// (`AUTOMATON_PARALLELISM` transitions per row).
    ///
    /// Layout per row (q_automaton ON):
    ///  - Group g: `adv[N*g]`=source, `adv[N*g+1]`=letter, `adv[N*g+2]`=output
    ///    (N=`NB_AUTOMATON_COLS`).
    ///  - Target of group g: `adv[N*(g+1)]` (cur) for non-last groups, `adv[0]`
    ///    (next) for last.
    ///
    /// The final row handles remaining bytes (< AUTOMATON_PARALLELISM), the
    /// final-state check, and zero-padding for unused groups.
    pub(super) fn parse_automaton(
        &self,
        layouter: &mut impl Layouter<F>,
        automaton: &NativeAutomaton<F>,
        input: &[AssignedNative<F>],
    ) -> Result<Vec<AssignedNative<F>>, Error> {
        let init_state: AssignedNative<F> =
            self.native_gadget.assign_fixed(layouter, automaton.initial_state)?;
        let invalid_letter: AssignedNative<F> =
            self.native_gadget.assign_fixed(layouter, F::from(ALPHABET_MAX_SIZE as u64))?;
        let zero: AssignedNative<F> = self.native_gadget.assign_fixed(layouter, F::ZERO)?;

        layouter.assign_region(
            || "parsing layout",
            |mut region| {
                let mut offset = 0;
                let mut outputs = Vec::with_capacity(input.len());

                // Assign initial state.
                let mut state = init_state.copy_advice(
                    || "initial state",
                    &mut region,
                    self.config.advice_cols[0],
                    offset,
                )?;

                // Process AUTOMATON_PARALLELISM bytes per row.
                for chunk in input.chunks(AUTOMATON_PARALLELISM) {
                    for (batch, letter) in chunk.iter().enumerate() {
                        self.apply_one_transition(
                            &mut region,
                            automaton,
                            &mut state,
                            letter,
                            batch,
                            &mut outputs,
                            &mut offset,
                        )?;
                    }
                }

                // Final-state check + padding on the last row.
                #[allow(clippy::modulo_one)]
                self.assert_final_state(
                    &mut region,
                    &invalid_letter,
                    &zero,
                    input.len() % AUTOMATON_PARALLELISM,
                    &mut offset,
                )?;

                Ok(outputs)
            },
        )
    }

    #[allow(clippy::too_many_arguments)]
    /// Applies one automaton transition at position `batch` within the current
    /// row. Assumes that `state` (the source) is already assigned at the
    /// correct cell.
    ///
    /// Copies the `letter`, assigns the `output` and the next state, then
    /// updates `state`. When `batch` is the last group in the row, the offset
    /// is incremented and the next state is placed at adv\[0\] of the following
    /// row.
    fn apply_one_transition(
        &self,
        region: &mut Region<'_, F>,
        automaton: &NativeAutomaton<F>,
        state: &mut AssignedNative<F>,
        letter: &AssignedNative<F>,
        batch: usize,
        outputs: &mut Vec<AssignedNative<F>>,
        offset: &mut usize,
    ) -> Result<(), Error> {
        self.config.q_automaton.enable(region, *offset)?;

        let base = NB_AUTOMATON_COLS * batch;
        letter.copy_advice(
            || format!("letter batch {batch}"),
            region,
            self.config.advice_cols[base + 1],
            *offset,
        )?;

        let (next_state_val, output_val) = automaton.next_transition(state, letter)?;

        let output = region.assign_native(
            || format!("output batch {batch}"),
            self.config.advice_cols[base + 2],
            *offset,
            || output_val,
        )?;
        outputs.push(output);

        let target_col = if batch == AUTOMATON_PARALLELISM - 1 {
            *offset += 1;
            0
        } else {
            base + NB_AUTOMATON_COLS
        };
        *state = region.assign_native(
            || format!("next state batch {batch}"),
            self.config.advice_cols[target_col],
            *offset,
            || next_state_val,
        )?;

        Ok(())
    }

    /// Checks that the current state is a final state, by looking up the dummy
    /// transition `(state, 256, 0, 0)`. Fills remaining groups with zeros
    /// (matching the dummy `(0,0,0,0)` table entry) and assigns the terminal
    /// row (`adv[0] = 0`, target of the last group).
    fn assert_final_state(
        &self,
        region: &mut Region<'_, F>,
        invalid_letter: &AssignedNative<F>,
        zero: &AssignedNative<F>,
        batch: usize,
        offset: &mut usize,
    ) -> Result<(), Error> {
        self.config.q_automaton.enable(region, *offset)?;

        // Final-state check (letter=256; output=0 and target=0 will be assigned as part
        // of the trailing zeroes).
        let base = NB_AUTOMATON_COLS * batch;
        invalid_letter.copy_advice(
            || format!("final check letter ({ALPHABET_MAX_SIZE})"),
            region,
            self.config.advice_cols[base + 1],
            *offset,
        )?;

        // Zero-fill remaining columns on the current row + terminal 0.
        for col in (base + 2)..(NB_AUTOMATON_COLS * AUTOMATON_PARALLELISM) {
            zero.copy_advice(
                || "parsing trailing 0",
                region,
                self.config.advice_cols[col],
                *offset,
            )?;
        }
        *offset += 1;
        zero.copy_advice(
            || "parsing trailing 0",
            region,
            self.config.advice_cols[0],
            *offset,
        )?;

        Ok(())
    }
}

impl<F> ScannerChip<F>
where
    F: CircuitField + Ord,
{
    /// Loads the automaton data (both static library and dynamic regexes) into
    /// a single fixed lookup table. Notably:
    ///
    ///  - The dummy transition `(0,0,0,0)` is added since the empty lookup rows
    ///    will be filled by it.
    ///  - Self-loop transitions `(s, 256, s, 0)` for initial and final states
    ///    are part of every [`NativeAutomaton`] (added during conversion from
    ///    [`Automaton`](super::automaton::Automaton)). These allow
    ///    [`parse_varlen`](`ScannerChip::parse_varlen`) to skip [`ScannerVec`]
    ///    filler elements.
    ///  - Dummy transitions `(s, 256, 0, 0)` are added for all final states `s`
    ///    to emulate final-state checking.
    pub(crate) fn load_automata_table(&self, layouter: &mut impl Layouter<F>) -> Result<(), Error> {
        let cache = self.automaton_cache.borrow();
        layouter.assign_table(
            || "automaton table",
            |mut table| {
                let mut offset = 0;
                let mut add_entry =
                    |source: F, letter: F, target: F, output: F| -> Result<(), Error> {
                        table.assign_cell(
                            || "t_source",
                            self.config.t_source,
                            offset,
                            || Value::known(source),
                        )?;
                        table.assign_cell(
                            || "t_letter",
                            self.config.t_letter,
                            offset,
                            || Value::known(letter),
                        )?;
                        table.assign_cell(
                            || "t_target",
                            self.config.t_target,
                            offset,
                            || Value::known(target),
                        )?;
                        table.assign_cell(
                            || "t_output",
                            self.config.t_output,
                            offset,
                            || Value::known(output),
                        )?;
                        offset += 1;
                        Ok(())
                    };

                // Dummy transition for empty rows.
                add_entry(F::ZERO, F::ZERO, F::ZERO, F::ZERO)?;

                let filler = F::from(ALPHABET_MAX_SIZE as u64);
                // Transitions and final-state checks for every used automaton.
                // Self-loop transitions on the filler letter for initial/final
                // states are already part of the NativeAutomaton (added during
                // conversion from Automaton).
                for automaton in cache.values() {
                    for (source, inner) in automaton.transitions.iter() {
                        for (letter, (target, output_extr)) in inner.iter() {
                            assert!(
                                *source != F::ZERO && *target != F::ZERO,
                                "sanity check failed: the circuit requires that state 0 \
                                 is not used, but the automaton generation failed to \
                                 ensure it."
                            );
                            add_entry(*source, *letter, *target, *output_extr)?
                        }
                    }
                    for state in automaton.final_states.iter() {
                        // Dummy transition to the stuck state 0 to represent
                        // final-state checks.
                        add_entry(*state, filler, F::ZERO, F::ZERO)?
                    }
                }
                Ok(())
            },
        )
    }
}

impl<F> ScannerChip<F>
where
    F: CircuitField + Ord,
{
    /// Resolves an [`AutomatonParser`] to a [`NativeAutomaton`], caching the
    /// result. On first use the raw automaton (from the static library or from
    /// a regex) is offset so that its states don't collide with any previously
    /// resolved automaton.
    fn resolve_automaton(&self, parser: &AutomatonParser) -> NativeAutomaton<F> {
        if let Some(aut) = self.automaton_cache.borrow().get(parser) {
            return aut.clone();
        }

        let raw_automaton = match parser {
            AutomatonParser::Static(spec) => self.config.static_library[spec].clone().1,
            AutomatonParser::Dynamic(regex) => regex.to_automaton(),
        };
        // Sanity check: check that offsetting the states does not create collisions
        // between automata transitions. Should be enforced by the automaton library,
        // unless bugged.
        let nb_states = raw_automaton.nb_states;
        assert!(
            (raw_automaton.transitions.iter())
                .flat_map(|(s, inner)| inner.values().map(|(t, _)| *t).chain([*s]))
                .chain(raw_automaton.final_states.iter().copied())
                .chain([raw_automaton.initial_state])
                .all(|state| state < nb_states),
            "bug in automaton library: improper state numbering"
        );

        let offset = {
            let mut ms = self.max_state.borrow_mut();
            let o = *ms;
            *ms += raw_automaton.nb_states;
            o
        };
        let native: NativeAutomaton<F> = raw_automaton.offset_states(offset).into();
        self.automaton_cache.borrow_mut().insert(parser.clone(), native.clone());
        native
    }

    /// Parses `input` in-circuit w.r.t. a regular expression / transducer and
    /// outputs the sequence of integers it produces. The parser may either be
    /// part of a static library (faster to parse) or an arbitrary regex (more
    /// costly but supports any regex). Both variants use the same fixed lookup
    /// table mechanism.
    pub fn parse(
        &self,
        layouter: &mut impl Layouter<F>,
        parser: AutomatonParser,
        input: &[AssignedByte<F>],
    ) -> Result<Vec<AssignedNative<F>>, Error> {
        let automaton = self.resolve_automaton(&parser);
        let native_input: Vec<AssignedNative<F>> = input.iter().map(AssignedNative::from).collect();
        self.parse_automaton(layouter, &automaton, &native_input)
    }

    /// Parses the variable-length `input` in-circuit w.r.t. a regular
    /// expression / transducer and returns the sequence of markers it produces.
    ///
    /// The returned vector has the same length as `input`'s buffer (`M`
    /// elements). It inherits the same
    /// `get_limits`, and
    /// `padding_flags` as `input`. Filler
    /// positions in the output are constrained to 0 (the self-loop transitions
    /// on initial/final states output marker 0).
    pub fn parse_varlen<const M: usize, const A: usize>(
        &self,
        layouter: &mut impl Layouter<F>,
        parser: AutomatonParser,
        input: &ScannerVec<F, M, A>,
    ) -> Result<AssignedVector<F, AssignedNative<F>, M, A>, Error> {
        let automaton = self.resolve_automaton(&parser);

        // Parse the buffer directly. Filler positions read `ALPHABET_MAX_SIZE`
        // and hit the self-loop transitions (added during NativeAutomaton
        // construction), outputting marker 0.
        let buffer = self.parse_automaton(layouter, &automaton, &*input.buffer)?;
        Ok(AssignedVector::new(
            Box::new(buffer.try_into().unwrap()),
            input.len().clone(),
        ))
    }
}

#[cfg(test)]
mod test {
    use itertools::Itertools;
    use midnight_proofs::{
        circuit::{Layouter, SimpleFloorPlanner, Value},
        dev::MockProver,
        plonk::{Circuit, ConstraintSystem, Error},
    };

    use super::{
        super::{AutomatonParser, regex::Regex},
        ScannerChip,
    };
    use crate::{
        CircuitField,
        field::AssignedNative,
        instructions::{AssertionInstructions, AssignmentInstructions},
        testing_utils::FromScratch,
        types::AssignedByte,
        utils::circuit_modeling::{circuit_to_json, cost_measure_end, cost_measure_start},
    };

    #[derive(Clone, Debug)]
    struct RegexCircuit<F> {
        input: Vec<Value<u8>>,
        output: Vec<Value<F>>,
        regex: Regex,
    }

    impl<F: CircuitField> RegexCircuit<F> {
        fn new(s: &str, output: &[usize], regex: Regex) -> Self {
            let input = s.bytes().map(Value::known).collect::<Vec<_>>();
            let output =
                output.iter().map(|&x| Value::known(F::from(x as u64))).collect::<Vec<_>>();
            RegexCircuit {
                input,
                output,
                regex,
            }
        }
    }

    impl<F> Circuit<F> for RegexCircuit<F>
    where
        F: CircuitField + Ord,
    {
        type Config = <ScannerChip<F> as FromScratch<F>>::Config;

        type FloorPlanner = SimpleFloorPlanner;

        type Params = ();

        fn without_witnesses(&self) -> Self {
            unreachable!()
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
            let committed_instance_column = meta.instance_column();
            let instance_column = meta.instance_column();
            ScannerChip::configure_from_scratch(
                meta,
                &mut vec![],
                &mut vec![],
                &[committed_instance_column, instance_column],
            )
        }

        fn synthesize(
            &self,
            config: Self::Config,
            mut layouter: impl Layouter<F>,
        ) -> Result<(), Error> {
            let scanner_chip = ScannerChip::<F>::new_from_scratch(&config);

            let input: Vec<AssignedByte<F>> =
                scanner_chip.native_gadget.assign_many(&mut layouter, &self.input.clone())?;
            let output: Vec<AssignedNative<F>> =
                scanner_chip.native_gadget.assign_many(&mut layouter, &self.output)?;

            cost_measure_start(&mut layouter);
            let parsed_output = scanner_chip.parse(
                &mut layouter,
                AutomatonParser::Dynamic(self.regex.clone()),
                &input,
            )?;
            cost_measure_end(&mut layouter);
            assert!(
                parsed_output.len() == output.len(),
                "test failed: the lengths of the
            parsed output (len = {}) and of the expected output (len = {}) are
            different",
                parsed_output.len(),
                output.len()
            );
            parsed_output.iter().zip_eq(output.iter()).try_for_each(|(o1, o2)| {
                scanner_chip.native_gadget.assert_equal(&mut layouter, o1, o2)
            })?;

            scanner_chip.load_from_scratch(&mut layouter)
        }
    }

    fn parsing_one_test(
        test_index: usize,
        cost_model: bool,
        input: &str,
        output: &[usize],
        circuit: &RegexCircuit<midnight_curves::Fq>,
        must_pass: bool,
    ) {
        assert!(
            !cost_model || must_pass,
            ">> [test {test_index}] (bug) if cost_model is set to true, must_pass should be set to true"
        );
        let prover = MockProver::<midnight_curves::Fq>::run(circuit, vec![vec![], vec![]]);
        if must_pass {
            println!(
                ">> [test {test_index}] Parsing input {}, which should pass (output: {:?})",
                input, output
            );
            prover.unwrap().assert_satisfied()
        } else {
            match prover {
                Ok(prover) => {
                    if let Ok(()) = prover.verify() {
                        panic!(
                            ">> [test {test_index}] (bug) input {} is incorrectly accepted (output {:?})",
                            input, output
                        )
                    } else {
                        println!(
                            ">> [test {test_index}] The verifier failed on input {}, which is expected",
                            input
                        )
                    }
                }
                Err(_) => println!(
                    ">> [test {test_index}] The prover failed on input {}, which is (supposedly) expected",
                    input
                ),
            }
        }

        if cost_model {
            circuit_to_json::<midnight_curves::Fq>(
                "Scanner",
                &format!(
                    "automaton parsing perf (input length = {})",
                    circuit.input.len()
                ),
                circuit.clone(),
            );
        }
    }

    // A test to check the validity of the circuit.
    fn basic_test(test_index: usize, input: &str, output: &[usize], regex: Regex, must_pass: bool) {
        parsing_one_test(
            test_index,
            false,
            input,
            output,
            &RegexCircuit::new(input, output, regex),
            must_pass,
        )
    }

    // A test for inputs that do not match the tested regex.
    fn basic_fail_test(test_index: usize, input: &str, regex: Regex) {
        basic_test(test_index, input, &vec![0; input.len()], regex, false)
    }

    // A test to record the performances of the circuit in the golden files.
    fn perf_test(test_index: usize, input: &str, regex: Regex) {
        println!("\n>> Performance test, input size {}:", input.len());
        let output = vec![0; input.len()];
        parsing_one_test(
            test_index,
            true,
            input,
            &output,
            &RegexCircuit::new(input, &output, regex),
            true,
        )
    }

    #[test]
    // Tests automaton parsing with a single regex.
    fn parsing_test() {
        let regex0 = Regex::hard_coded_example0();
        let regex1 = Regex::hard_coded_example1();

        // Correct inputs for automaton 0.
        basic_test(0, "hello (world)!!!!!", &[0; 18], regex0.clone(), true);
        basic_test(0, "hello (world)!!!!!", &[1; 18], regex0.clone(), false); // Variant with a wrong output.
        basic_test(
            1,
            "hello (world)!!!!!oipdsfihs32,;'p'';@",
            &[0; 37],
            regex0.clone(),
            true,
        );
        basic_test(2, "hello (world)  !!!!!", &[0; 20], regex0.clone(), true);
        basic_test(2, "hello (world)  !!!!!", &[1; 20], regex0.clone(), false); // Variant with a wrong output.
        basic_test(3, "hello (world  )!!!!!", &[0; 20], regex0.clone(), true);
        basic_test(4, "hello (  world)!!!!!", &[0; 20], regex0.clone(), true);
        basic_test(
            5,
            "hello  hello hello  (world , world ) !!!!!",
            &[0; 42],
            regex0.clone(),
            true,
        );
        basic_test(
            6,
            "hello  hello hello  (world , world ) !!!!!  ;'{][0(*&6235%  /.,><",
            &[0; 65],
            regex0.clone(),
            true,
        );
        basic_test(
            7,
            "hello   hello  hello ( world,world  , world )!!!!!",
            &[0; 50],
            regex0.clone(),
            true,
        );

        // Incorrect inputs for automaton 0:
        // Missing '!'.
        basic_fail_test(8, "hello (world)!!!!", regex0.clone());
        // Additional '!'.
        basic_fail_test(9, "hello (world)!!!!!!", regex0.clone());
        // Missing '('.
        basic_fail_test(10, "hello world)!!!!!", regex0.clone());
        // Spelling.
        basic_fail_test(11, "hello (warudo)!!!!!", regex0.clone());
        // Missing space before '('.
        basic_fail_test(12, "hello hello hello(world)!!!!!", regex0.clone());
        // "world"s should be separated by ','.
        basic_fail_test(
            13,
            "hello  hello hello  (world  world ) !!!!!",
            regex0.clone(),
        );
        // Missing space.
        basic_fail_test(14, "hello hellohello ( world,world )!!!!!", regex0.clone());
        // Spaces between '!'s.
        basic_fail_test(15, "hello hellohello ( world,world )!!! !!", regex0.clone());

        // Correct inputs for automaton 1.
        basic_test(
            16,
            "holy hell !!!",
            &[0, 1, 2, 1, 0, 0, 1, 2, 2, 0, 1, 1, 1],
            regex1.clone(),
            true,
        );
        basic_test(16, "holy hell !!!", &[0; 13], regex1.clone(), false); // Variant with a wrong output.
        basic_test(
            17,
            "holy   hell    !!!!!!",
            &[
                0, 1, 2, 1, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
            ],
            regex1.clone(),
            true,
        );
        basic_test(17, "holy   hell    !!!!!!", &[0; 21], regex1.clone(), false); // Variant with a wrong output.
        basic_test(
            18,
            "holyyyy hell !!!",
            &[0, 1, 2, 1, 1, 1, 1, 0, 0, 1, 2, 2, 0, 1, 1, 1],
            regex1.clone(),
            true,
        );
        basic_test(
            19,
            "holyyyy   hell    !!!!!!",
            &[
                0, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
            ],
            regex1.clone(),
            true,
        );

        // Incorrect inputs for automaton 1:
        // Missing space.
        basic_fail_test(20, "holy hell!!!", regex1.clone());
        basic_fail_test(21, "holyhell !!!", regex1.clone());
        basic_fail_test(22, "holyhell!!!", regex1.clone());
        basic_fail_test(23, "holyyyy hell!!!", regex1.clone());
        basic_fail_test(24, "holyyyyhell    !!!!!!", regex1.clone());
        // Missing '!'.
        basic_fail_test(25, "holy hell ", regex1.clone());
        basic_fail_test(26, "holyyyy      hell   ", regex1.clone());
        // Additional 'l'.
        basic_fail_test(27, "holy hellllll !!!", regex1);

        // Performance inputs for the golden files, using automaton 0, for an input of
        // 50 bytes.
        perf_test(
            28,
            "hello hello  hello (world, world  , world )  !!!!!",
            regex0,
        );
    }

    // ---- Multi-regex / caching tests ----

    /// A circuit that parses two inputs against dynamically-provided regexes.
    /// When both regexes are equal, the second call should hit the cache.
    /// `must_cache` controls whether this is asserted.
    #[derive(Clone, Debug)]
    struct DynamicRegexCircuit<F: CircuitField> {
        regex1: Regex,
        input1: Vec<Value<u8>>,
        output1: Vec<Value<F>>,
        regex2: Regex,
        input2: Vec<Value<u8>>,
        output2: Vec<Value<F>>,
        must_cache: bool,
    }

    impl<F: CircuitField> DynamicRegexCircuit<F> {
        fn new(
            regex1: Regex,
            input1: &str,
            output1: &[usize],
            regex2: Regex,
            input2: &str,
            output2: &[usize],
            must_cache: bool,
        ) -> Self {
            Self {
                regex1,
                input1: input1.bytes().map(Value::known).collect(),
                output1: output1.iter().map(|&x| Value::known(F::from(x as u64))).collect(),
                regex2,
                input2: input2.bytes().map(Value::known).collect(),
                output2: output2.iter().map(|&x| Value::known(F::from(x as u64))).collect(),
                must_cache,
            }
        }
    }

    impl<F> Circuit<F> for DynamicRegexCircuit<F>
    where
        F: CircuitField + Ord,
    {
        type Config = <ScannerChip<F> as FromScratch<F>>::Config;
        type FloorPlanner = SimpleFloorPlanner;
        type Params = ();

        fn without_witnesses(&self) -> Self {
            unreachable!()
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
            let committed_instance_column = meta.instance_column();
            let instance_column = meta.instance_column();
            ScannerChip::configure_from_scratch(
                meta,
                &mut vec![],
                &mut vec![],
                &[committed_instance_column, instance_column],
            )
        }

        fn synthesize(
            &self,
            config: Self::Config,
            mut layouter: impl Layouter<F>,
        ) -> Result<(), Error> {
            let scanner_chip = ScannerChip::<F>::new_from_scratch(&config);

            // First parse.
            let input1: Vec<AssignedByte<F>> =
                scanner_chip.native_gadget.assign_many(&mut layouter, &self.input1)?;
            let output1: Vec<AssignedNative<F>> =
                scanner_chip.native_gadget.assign_many(&mut layouter, &self.output1)?;
            let parsed1 = scanner_chip.parse(
                &mut layouter,
                AutomatonParser::Dynamic(self.regex1.clone()),
                &input1,
            )?;
            assert_eq!(parsed1.len(), output1.len(), "first output length mismatch");
            parsed1.iter().zip_eq(output1.iter()).try_for_each(|(o1, o2)| {
                scanner_chip.native_gadget.assert_equal(&mut layouter, o1, o2)
            })?;

            // Second parse.
            let input2: Vec<AssignedByte<F>> =
                scanner_chip.native_gadget.assign_many(&mut layouter, &self.input2)?;
            let output2: Vec<AssignedNative<F>> =
                scanner_chip.native_gadget.assign_many(&mut layouter, &self.output2)?;
            let parsed2 = scanner_chip.parse(
                &mut layouter,
                AutomatonParser::Dynamic(self.regex2.clone()),
                &input2,
            )?;
            assert_eq!(
                parsed2.len(),
                output2.len(),
                "second output length mismatch"
            );
            parsed2.iter().zip_eq(output2.iter()).try_for_each(|(o1, o2)| {
                scanner_chip.native_gadget.assert_equal(&mut layouter, o1, o2)
            })?;

            // Check caching: with the same regex used twice, only 1 entry
            // should be in the cache. With 2 distinct regexes, 2 entries.
            let cache_size = scanner_chip.automaton_cache.borrow().len();
            if self.must_cache {
                assert_eq!(cache_size, 1, "expected 1 cached regex, got {cache_size}");
            } else {
                assert_eq!(cache_size, 2, "expected 2 cached regexes, got {cache_size}");
            }

            scanner_chip.load_from_scratch(&mut layouter)
        }
    }

    fn dynamic_basic_test(
        test_index: usize,
        cost_model: bool,
        entry1: (Regex, &str, &[usize]),
        entry2: (Regex, &str, &[usize]),
        must_pass: bool,
        must_cache: bool,
    ) {
        assert!(
            !cost_model || must_pass,
            ">> [dynamic test {test_index}] (bug) if cost_model is set to true, must_pass should be set to true"
        );
        let circuit = DynamicRegexCircuit::<midnight_curves::Fq>::new(
            entry1.0, entry1.1, entry1.2, entry2.0, entry2.1, entry2.2, must_cache,
        );
        let prover = MockProver::<midnight_curves::Fq>::run(&circuit, vec![vec![], vec![]]);
        if must_pass {
            println!(
                ">> [dynamic test {test_index}] Parsing inputs '{}' and '{}', which should pass (cache: {must_cache})",
                entry1.1, entry2.1
            );
            prover.unwrap().assert_satisfied()
        } else {
            match prover {
                Ok(prover) => {
                    if let Ok(()) = prover.verify() {
                        panic!(
                            ">> [dynamic test {test_index}] inputs '{}' / '{}' incorrectly accepted",
                            entry1.1, entry2.1
                        )
                    } else {
                        println!(">> [dynamic test {test_index}] verifier failed (expected)",)
                    }
                }
                Err(_) => println!(">> [dynamic test {test_index}] prover failed (expected)",),
            }
        }

        if cost_model {
            circuit_to_json::<midnight_curves::Fq>(
                "Scanner",
                &format!(
                    "multi-regex parsing perf (input length = {})",
                    entry1.1.len()
                ),
                circuit,
            );
        }
    }

    #[test]
    fn dynamic_parsing_test() {
        let regex1 = Regex::hard_coded_example1();
        let regex2 = Regex::hard_coded_example0();

        // Two correct inputs with the same regex, cache expected.
        dynamic_basic_test(
            0,
            false,
            (
                regex1.clone(),
                "holy hell !!!",
                &[0, 1, 2, 1, 0, 0, 1, 2, 2, 0, 1, 1, 1],
            ),
            (
                regex1.clone(),
                "holyyyy hell !!!",
                &[0, 1, 2, 1, 1, 1, 1, 0, 0, 1, 2, 2, 0, 1, 1, 1],
            ),
            true,
            true,
        );

        // Same regex, wrong outputs on second input.
        dynamic_basic_test(
            1,
            false,
            (
                regex1.clone(),
                "holy hell !!!",
                &[0, 1, 2, 1, 0, 0, 1, 2, 2, 0, 1, 1, 1],
            ),
            (regex1.clone(), "holy hell !!!", &[0; 13]),
            false,
            true,
        );

        // Same regex, second input doesn't match (missing space).
        dynamic_basic_test(
            2,
            false,
            (
                regex1.clone(),
                "holy hell !!!",
                &[0, 1, 2, 1, 0, 0, 1, 2, 2, 0, 1, 1, 1],
            ),
            (regex1.clone(), "holy hell!!!", &[0; 12]),
            false,
            true,
        );

        // Two different regexes, no cache expected.
        dynamic_basic_test(
            3,
            false,
            (
                regex1.clone(),
                "holy hell !!!",
                &[0, 1, 2, 1, 0, 0, 1, 2, 2, 0, 1, 1, 1],
            ),
            (regex2, "hello (world)!!!!!", &[0; 18]),
            true,
            false,
        );

        // Performance test for the golden files, using an input of 50 bytes.
        let perf_input = "holyyyyyyyyy   hell    !!!!!!!!!!!!!!!!!!!!!!!!!!!";
        #[rustfmt::skip]
        let perf_output: &[usize] = &[
            0, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0,
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
        ];
        dynamic_basic_test(
            4,
            true,
            (regex1.clone(), perf_input, perf_output),
            (regex1, perf_input, perf_output),
            true,
            true,
        );
    }

    // ---- parse_varlen tests ----

    #[derive(Clone, Debug)]
    struct VarlenParseCircuit<F: CircuitField> {
        input: Value<Vec<u8>>,
        /// Full M-element expected output buffer (0 for fillers, markers for
        /// payload).
        expected_buffer: [Value<F>; 32],
        regex: Regex,
    }

    impl<F: CircuitField> VarlenParseCircuit<F> {
        fn new(input: &[u8], payload_output: &[usize], regex: Regex) -> Self {
            use crate::vec::get_lims;

            // Compute where the payload lands in the M=32, A=1 buffer.
            let range = get_lims::<32, 1>(input.len());
            assert_eq!(
                payload_output.len(),
                range.len(),
                "payload_output length must match input length"
            );
            let mut buffer = [Value::known(F::ZERO); 32];
            for (pos, &marker) in range.zip(payload_output.iter()) {
                buffer[pos] = Value::known(F::from(marker as u64));
            }

            Self {
                input: Value::known(input.to_vec()),
                expected_buffer: buffer,
                regex,
            }
        }
    }

    impl<F> Circuit<F> for VarlenParseCircuit<F>
    where
        F: CircuitField + Ord,
    {
        type Config = <ScannerChip<F> as FromScratch<F>>::Config;
        type FloorPlanner = SimpleFloorPlanner;
        type Params = ();

        fn without_witnesses(&self) -> Self {
            unreachable!()
        }

        fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
            let instance_columns = [meta.instance_column(), meta.instance_column()];
            ScannerChip::configure_from_scratch(meta, &mut vec![], &mut vec![], &instance_columns)
        }

        fn synthesize(
            &self,
            config: Self::Config,
            mut layouter: impl Layouter<F>,
        ) -> Result<(), Error> {
            let scanner = ScannerChip::<F>::new_from_scratch(&config);
            let ng = &scanner.native_gadget;

            let input = scanner.assign_scanner_vec::<32, 1>(&mut layouter, self.input.clone())?;
            let expected: Vec<AssignedNative<F>> =
                ng.assign_many(&mut layouter, &self.expected_buffer)?;

            let parsed = scanner.parse_varlen(
                &mut layouter,
                AutomatonParser::Dynamic(self.regex.clone()),
                &input,
            )?;

            // Pointwise equality on the full buffer.
            for (out_cell, exp_cell) in parsed.buffer().iter().zip(expected.iter()) {
                ng.assert_equal(&mut layouter, out_cell, exp_cell)?;
            }

            scanner.load_from_scratch(&mut layouter)
        }
    }

    fn varlen_parse_test(input: &[u8], output: &[usize], regex: Regex, must_pass: bool) {
        type F = midnight_curves::Fq;
        let circuit = VarlenParseCircuit::<F>::new(input, output, regex);
        println!(
            ">> [varlen_parse] [must{} pass] input len={}",
            if must_pass { "" } else { " not" },
            input.len(),
        );
        let result = MockProver::run(&circuit, vec![vec![], vec![]]);
        match result {
            Ok(p) => {
                let verified = p.verify();
                if must_pass {
                    verified.expect("should have passed")
                } else {
                    assert!(verified.is_err(), "should have failed");
                }
            }
            Err(e) => assert!(!must_pass, "Prover failed unexpectedly: {:?}", e),
        }
        println!("... ok!");
    }

    #[test]
    fn parse_varlen_test() {
        let regex1 = Regex::hard_coded_example1();

        // Same test data as the fixed-length parsing_test, but via varlen.
        varlen_parse_test(
            b"holy hell !!!",
            &[0, 1, 2, 1, 0, 0, 1, 2, 2, 0, 1, 1, 1],
            regex1.clone(),
            true,
        );

        // Wrong output markers.
        varlen_parse_test(b"holy hell !!!", &[0; 13], regex1.clone(), false);

        // Invalid input (missing space).
        varlen_parse_test(b"holy hell!!!", &[0; 12], regex1.clone(), false);

        // Short input (single-chunk payload to exercise the padding_flag fix).
        varlen_parse_test(
            b"holyyyy hell !!!",
            &[0, 1, 2, 1, 1, 1, 1, 0, 0, 1, 2, 2, 0, 1, 1, 1],
            regex1,
            true,
        );
    }
}
