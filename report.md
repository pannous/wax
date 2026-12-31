# Cloud landing suite: land-cloud-loop-module-empties-b

## Setup warnings
none

- Branch: land-cloud-loop-module-empties-b, 304e798b, "chore: areas for the cloud"; first parent 56f8eadb; main e02caede.
- Areas: cloud-areas line (27 areas: hello check check_wanted optional_page optional_wanted for_page for_wanted loops iteration_wanted global_write mutability mutability_wanted use_page use_wanted library modules modules_wanted module_types native effects functions_calls functions_wanted lambda_page rules language_proof checker_proof samples). 30 test files ran, 0 reported not run except test_native.sh (skipped: unchanged vs origin/main). Result-file names did not map 1:1 to area names, so Areas asked vs run was not checked name by name.
- Baseline: de771e88 (79 min old): 6762 ✓, 276 ✗, 22 ⊘ in 504 tests (full suite).
- This run: 916 ✓, 26 ✗, 3 ⊘ in 30 tests, 7711 s (~128 min).
- Red files: test_effects_wanted, test_functions_wanted, test_iteration_wanted, test_optional_wanted, wax/test_effects, wax/test_effects_refusals_wanted, wax/test_modules.
- NEWLY FAILING (by name vs baseline): none.
- NEW lines: none.
- NEWLY PASSING: 1 (✓ lib/markup.laws.wax verifies); the baseline covers the whole suite, so a larger count is not meaningful.
- Native wax built: hello green with the tree's compiler (no build errors noted). Compiler packed: yes (wax1-7a6913e7746f1c19, 8.0M).
- Some proof/library tests were killed by guarded.sh and restarted during the run (long Lean tests, ~1h).
