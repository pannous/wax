# Cloud landing suite: land-cloud-simplify-emitter

## Setup warnings
none

- Branch: land-cloud-simplify-emitter, f046fc9 "refactor: an instruction the emitter writes often has one short name, and a slot, a place and a literal are found one way"
- First parent: 130a468; main: ad7dbc5
- Note: the push that fired the routine was land-cloud-simplify-readings; per the instructions the newest unclaimed branch was taken, which was land-cloud-simplify-emitter.
- Areas: from the commit's cloud-areas line (30 areas). Areas asked: assignment_page cli closure_page direct_run_proof_steps effects enum_page equality_page errors fast_ints_wanted for_page functions_calls functions_returns language_proof library lists lists_page loops maps_page native numbers_written optional_page reflection_page runtime_page samples struct_page texts variants_shown wasm_wanted world . Areas run: all of them; none NOT RUN. Samples folder present.
- Baseline: 44ee516 (31 minutes old at fetch), main full suite: 6417 ✓, 300 ✗, 23 ⊘ in 501 tests
- This run: wax tests: 1346 ✓, 23 ✗, 9 ⊘ skipped in 39 tests, 4999 s; failed: test_effects_wanted.wax test_errors_wanted.wax test_fast_ints_wanted.wax wax/test_cli_wanted.wax wax/test_effects.wax wax/test_e

## Newly failing
none (all 23 ✗ are also red in main's baseline, by test name)

## NEW lines (test file absent from baseline)
none

## Newly passing: 2 (compared by name across the baseline's reds)
- a standalone wax runs a program and verifies a file with no seed folder beside it
- wax verify gives each axiom and law its verdict, from any folder

## Notes
- Tests took ~83 minutes (4999 s); test_language_proof.sh and test_samples.sh ran to the 3600 s guard cap (one run was Killed by the guard).
- Native wax built: yes (hello green, 13 ✓ in 10 s). Compiler packed: yes (wax1-b848db049c31895f, 5.8M). Setup: 37 s.
