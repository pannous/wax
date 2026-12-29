INCOMPLETE: native (run.sh skipped test_native.sh: nothing under its paths changed since origin/main)

# Landing suite: land-cloud-nat-product-slow

## Setup warnings
none

- Branch: land-cloud-nat-product-slow, 3db0d9d "fix: a product of two values that are at least 0 is at least 0 by a law of int"
- First parent: 93ba407; main: bad3e8e
- Areas: cloud-areas line from the commit (38 areas, not the whole suite)
- Areas asked: certificates checker_proof direct_run_proof_steps functions_calls int_page intervals language_proof law_runs laws laws_page loops math native numbers operators proof_page rules samples subtype_laws theory theory_arithmetic theory_connectives theory_effects theory_elaborate theory_induction theory_logic theory_measures theory_nested theory_overloads theory_prelude_checked theory_prelude_numbers theory_proof_steps theory_statements theory_subtypes theory_untyped theory_values theory_verify verified_build 
- Areas run: all but native (NOT RUN: test_native.sh)
- Baseline: ee3091e, 73 minutes old (full suite, 6444 ✓, 289 ✗, 23 ⊘ in 501 tests)
- This run: wax tests: 1160 ✓, 117 ✗, 3 ⊘ skipped in 51 tests, 8397 s
- NEWLY FAILING: 0 (all 117 red names are also red in the baseline)
- NEW lines (test files absent from baseline): 0 found
- NEWLY PASSING: 3: a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other
- Samples folder present; samples ran (test_samples.sh.txt present)
- Tree's native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (7.2M, wax1-09914f586730e6fc)
- Setup: 44 s; run: ~140 min
