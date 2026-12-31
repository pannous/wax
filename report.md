# Cloud landing suite: land-cloud-list-add-2

## Setup warnings
none

- Branch: land-cloud-list-add-2 db930e5c "cloud test of list-add with the split fixed"; first parent bfd90095; main bfd90095
- Areas: from the commit's cloud-areas line (31 areas)
- Areas asked: certificates checker_proof direct_run_proof_steps functions_calls lambda_page language_proof law_runs laws_page library proof_page rules samples subtype_laws theory theory_arithmetic theory_connectives theory_effects theory_elaborate theory_induction theory_logic theory_measures theory_nested theory_overloads theory_prelude_checked theory_prelude_numbers theory_proof_steps theory_statements theory_subtypes theory_untyped theory_values theory_verify 
- Areas run: all of them (each has a result file with ✓/✗ lines)
- NOT RUN: none
- Baseline: dd002240, 11 minutes old at fetch (hourly full suite)
- This run: wax tests: 1183 ✓, 108 ✗, 3 ⊘ skipped in 43 tests, 8599 s; failed: wax/test_theory.wax wax/test_theory_arithmetic.wax wax/test_theory_connective
- Baseline:  wax tests: 6819 ✓, 272 ✗, 23 ⊘ skipped in 505 tests, 8856 s; fai …
- NEWLY FAILING: none (all 108 ✗ are also red in main's baseline, by test name)
- NEW lines: none
- NEWLY PASSING: not meaningful for this areas run: the baseline holds 505 tests' files, this run 43, so 162 baseline-only reds are from test files that did not run (not attributable per line).
- Native wax built: yes (tree compiler built from seed; hello green 13 ✓)
- Compiler packed: yes (build.tar.xz, 8.0M)
- Setup: 46 s; run: about 143 min (8599 s), mostly waiting for job slots held by lean/verify jobs
- Failed test files are all in wax/test_theory*.wax (20 files, incl. *_wanted); samples 9 results, no ✗ there.
