INCOMPLETE: console, native (console has no test; test_native.sh skipped as nothing it covers changed since origin/main)

# Landing suite: land-cloud-used-module-facts

## Setup warnings
none

- Branch: land-cloud-used-module-facts, e625001 "test: the module fixes in the cloud"; first parent be115a3; main e02caed
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: checker_proof console direct_run_proof_steps effects events foreign frames functions_calls lambda_page language_proof markup modules native rules samples signals theory timers 
- Areas run: all asked except console (no test of console) and native (not run: nothing under its paths changed since origin/main)
- Baseline: f9d7571 (9 minutes old at fetch): 6771 ✓, 273 ✗, 22 ⊘ in 504 tests (whole suite)
- This run: 1224 ✓, 133 ✗, 3 ⊘ skipped in 50 tests, 8510 s (about 142 min)
- NEWLY FAILING (by name vs the baseline): 0
- NEW lines (test files the baseline lacks): 0
- NEWLY PASSING: 3 (ran-test names red in baseline, green now):
  - a position proved in range from the loop's bounds leaves no check
  - a universe never holds itself
  - levels do not include each other
  (run.txt also lists "wax/test_theory_logic.wax: Exists eliminates into Prop only" as fixed, green now.)
- Native wax built: yes (hello green, 13 ✓ in 10 s)
- Compiler packed: yes (wax1-a5b611ad0cb0d665, 8.0M)
- Setup: 36 s
- Red files in this run (all already red in the baseline): test_effects_wanted, test_markup_wanted, wax/test_effects, test_effects_refusals_wanted, test_modules, and the test_theory* files.
