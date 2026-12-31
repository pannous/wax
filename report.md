INCOMPLETE: native_c (no test of native_c exists; run.txt says "no test of native_c, not run")

# Cloud landing suite: land-cloud-library-searched-less

## Setup warnings
none

- Branch: land-cloud-library-searched-less, 6846c8d1, "chore: cloud run of the touched areas"
- First parent: f55a36f6; origin/main: d9f45f19
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: charged_page checker_proof closure_page direct_run_proof_steps functions_calls global_write language_proof library native_c numbers rules samples standard_library theory_verify 
- Areas run: all but native_c (17 tests; samples ran, 4 ✓)
- Baseline: 1ed4849b (14 min old at check) full suite 6855 ✓, 275 ✗ in 508 tests
- This run: wax tests: 844 ✓, 16 ✗, 3 ⊘ skipped in 17 tests, 6908 s
- Failed: wax/test_direct_run_proof_steps.wax (2), wax/test_theory_verify.wax (10), wax/test_theory_verify_wanted.wax (4)
- NEWLY FAILING: none. All 16 red lines are also red in the baseline. (run.txt lists 2 direct_run_proof_steps lines as "red and not in test/reds.txt"; both are red in the baseline too.)
- NEW lines: none. Newly passing: 0.
- Native wax built: yes (hello green). Compiler packed: yes (wax1-7de92548dd56b433, 8.0M)
- Setup: about 318 s (toolchain plus hello, packing). Run: about 115 min (checker_proof and library/language_proof were the slow ones; one test process was Killed by the guard, see run.txt line 3)
