# Landing suite: land-cloud-unused-pure-value-4

## Setup warnings
none

- Branch: land-cloud-unused-pure-value-4 @ 4458ef8f "test: unused pure value, final"; first parent 977a6405; origin/main e5305cbf
- Areas: from the commit's cloud-areas line (hello effects theory mutability mutable_page signals samples direct_run_proof_steps rules functions functions_calls operators as_page loops check callbacks law_runs types conversion). Areas asked = areas run (62 tests ran, 59 result files).
- Baseline: e5305cbf, 74 minutes old: 6539 ✓, 287 ✗, 23 ⊘ in 502 tests (whole suite)
- This run: wax tests: 1534 ✓, 141 ✗, 3 ⊘ skipped in 62 tests, 3720 s; failed: test_effects_want
- NEWLY FAILING (1): ✗ samples/modules/test_ffi_extended.wax prints its kept text: got < 10 , expected (empty) — possibly environment (ffi on Linux); not investigated. Also flagged by run.sh as red and not in test/reds.txt: wax/test_functions.wax "a function that gives nothing is no map's, at the user's line" (it is red in the baseline too by name).
- NEW lines (file not in baseline): none
- Newly passing: run.sh reports 2 fixed, green now: wax/test_theory.wax "the axioms a law rests on"; wax/test_theory_verify.wax "a proposition implies itself by the function giving its proof". (Name-based comm count against baseline is unreliable: baseline also holds files not run.)
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-e12d1a31cd8916b7, 7.8M).
- Setup: 33 s. Run: 62 minutes (3720 s).
