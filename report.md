# Cloud landing suite: land-cloud-eight-stack

## Setup warnings
none

- Branch: land-cloud-eight-stack @ 01ea645 "chore: cloud run of verified-build behind the others"
- First parent: f44ece9; main: 6899916
- Mode: areas run (cloud-areas line present)
- Areas asked: build_contracts build_identity closure_page erasure errors functions functions_calls hello lambda_page law_runs lists reflection_page samples theory_values verified_build 
- Areas run: all asked (22 test files, each has a result file); nothing under NOT RUN
- Baseline: 6899916, 6 hours old (hourly full suite): wax tests: 6281 ✓, 310 ✗, 23 ⊘ in 500 tests
- This run: wax tests: 716 ✓, 5 ✗, 6 ⊘ skipped in 22 tests, 1972 s
- NEWLY FAILING: none (the 5 red lines, in test_errors_wanted and test_functions_wanted, are all red in the baseline too)
- NEW lines (test file absent from baseline): none
- NEWLY PASSING: 0 among the files that ran
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-ce926d8ba2697b6a, 6.8M)
- Setup: 38 s; run: ~33 min
- Samples folder present; samples test ran
