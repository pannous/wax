# Cloud landing suite: land-cloud-let-value-in-proof

## Setup warnings
none

- Branch: land-cloud-let-value-in-proof, f619f81 "chore: areas for the cloud"; first parent b3703c4; origin/main ff2464e
- Areas: from the commit's cloud-areas line (60 areas, not the whole suite)
- Areas asked:  certificates check checker_proof direct_run_proof_steps enum_letters_wanted enum_page enum_wanted hello language_proof law_runs laws_page laws_wanted lean_export library matching matching_lists matching_wanted optional_page optional_wanted proof_page proof_refusals_wanted proof_wanted records records_used rules samples subtype_laws theory theory_arithmetic theory_connectives theory_connectives_wanted theory_effects theory_effects_wanted theory_elaborate theory_elaborate_wanted theory_excluded_middle_wanted theory_induction theory_logic theory_measures theory_measures_wanted theory_nested theory_overloads theory_prelude_checked theory_prelude_checked_wanted theory_prelude_numbers theory_proof_steps theory_recursors_wanted theory_statements theory_statements_wanted theory_subtypes theory_subtypes_wanted theory_untyped theory_values theory_verify theory_verify_wanted types types_letter types_own verified_build 
- Areas run: all 65 test files ran (each has a result file)
- Baseline: main's test/results.txt, f9d7571, 78 minutes old, a full-suite run: 6771 ✓, 273 ✗, 22 skipped in 504 tests (compared by test name, only tests that ran)
- This run: 1510 ✓, 132 ✗, 3 skipped in 65 tests, 9965 s
- Native wax built: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes (wax1-2c289d97e19f3e3c, /tmp/build.tar.xz 8.0 MB)
- Setup: 60 s; run: 166 minutes

## Newly failing (5, each green in the baseline)
✗ a proof by a module's axioms turns no certificate down in the next run: got 0, expected 1  (test_certificates.sh)
✗ a step of a proof along a number may have its fact written: got 0, expected 1
✗ assume, statement by reason, contradiction of assumption, and ☑ prove not P(1): got 0, expected 1
✗ full √2 irrationality proof verifies in the kernel: got 0, expected 1
✗ the √2 proof with 2b² and 4k² verifies: got 0, expected 1
(all five are proof/verify tests; the √2 ones took ~30 s each, possibly a Lean/verify timeout or slowness on this Linux box, not examined)

## NEW lines (test not in baseline): 0

## Newly passing: 3
a position proved in range from the loop's bounds leaves no check
a universe never holds itself
levels do not include each other

The other 127 red lines are red in the baseline too.
