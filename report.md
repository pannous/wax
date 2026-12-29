# Cloud landing suite: land-cloud-library-values-compared

## Setup warnings
none

- Branch: land-cloud-library-values-compared, df7153d, "chore: cloud run of library-values-compared on main"; first parent 8b99b81; main ee3091e
- Areas asked: cron functions guardrails json samples semver template time_patterns time_wanted time_zones traits types units 
- Areas run: the same (areas run, not the whole suite; 25 result files)
- Baseline: ee3091e, 3 hours old: 6444 ✓, 289 ✗ in 501 tests (whole suite)
- This run: wax tests: 524 ✓, 10 ✗, 3 ⊘ skipped in 24 tests, 1872 s; failed: test_functions_wanted.wax wax/test_guardrails.wax
- NEWLY FAILING: none (the red lines of the run all appear in the baseline)
- NEW lines: none
- NEWLY PASSING (ran files only): 0
- Tests red in this run, all also red in baseline: test_functions_wanted (3 to-definition lines), guardrails (one-fit, emit-infers-type, long-file, same-shape, one-owner, in-tree, copied-growth). run.sh flags wax/test_guardrails emit-infers-type as "red and not in test/reds.txt".
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-89834af3f8e3055a, 7.2M)
- Setup: 35 s toolchain; run: about 31 minutes
