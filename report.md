# Cloud landing suite: land-cloud-function-values-one

## Setup warnings
none

- Branch: land-cloud-function-values-one, ce4292cd, "test: cloud run of function-values-one"; first parent 83400ba9; main 1858f4ff
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: checker_proof direct_run_proof_steps dynamic functions_library functions_returns language_proof law_runs lists_page reflection_page samples theory_verify 
- Areas run: all of them (every asked area has a result file with ✓/✗ lines); the commit also names law_runs, theory_verify, etc. ran as wax/test_*. NOT RUN: none.
- Baseline: 3813c600, 5 hours old (chore: wax full suite): 6663 ✓, 275 ✗, 23 ⊘ in 503 tests
- This run: wax tests: 600 ✓, 14 ✗, 3 ⊘ skipped in 13 tests, 8977 s; failed: wax/test_theory_verify.wax wax/test_theory_verify_wanted.wax
- NEWLY FAILING: none (the 14 red lines all also fail in the baseline by test name)
- NEW lines (file absent from baseline): none found by name
- Newly passing: not attributable per file here (base reds not in the ran files were not counted); no red of this run is new
- Red lines of this run: test_theory_verify (13 reds, e.g. "a broken law shows its counterexample", "a level may be one above a named level") and one in test_lists_page ("c gathers its arguments into a list": no c takes (int,int,int))
- Native wax built: yes (hello green, 13 ✓ in 12 s)
- Compiler packed: yes (wax1-a303f8bad59d1ed5, 7.9M)
- Setup: 47 s; run: ~150 min
