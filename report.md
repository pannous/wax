# Cloud landing suite: land-cloud-twentieth

## Setup warnings
none

- Branch: land-cloud-twentieth, d7438a8, "test: functions in a list on the second batch"; first parent 744269f; origin/main 1d97c87
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: any_call_result check closure_page direct_run_proof_steps dynamic functions functions_calls join_any lambda_page lists rules samples types
- Areas run: all of them (25 tests, every one has a result file)
- Baseline: main test/results.txt, commit 47b91b4, 57 minutes old: `wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 9801 s` (whole suite)
- This run: `wax tests: 827 ✓, 3 ✗, 3 ⊘ skipped in 25 tests, 1817 s; failed: test_functions_wanted.wax`
- NEWLY FAILING: none. The 3 red lines (all in test_functions_wanted.wax) are also red in the baseline:
  - ✗ To square_english a number: return it times it: got line 22:4: nothing defines square_english, neither the program nor the library…
  - ✗ after to a definition head needs no parentheses: got line 18:72: no add_to takes (int, int); the nearest:, expected it compiles
  - ✗ an English To definition, as to defines: got line 23:50: nothing defines square_english, neither as a function nor as a field of int…
- NEW lines (test files absent from baseline): none
- NEWLY PASSING (among the files run): 0
- NOT RUN: none. Samples folder present; test_samples.sh green ("every sample with a kept text prints it", 1377 s)
- Native wax built: yes (hello green, 13 ✓ in 8 s)
- Compiler packed: yes (wax1-12e92afccfb98c8c, 7.9M, build.tar.xz)
- Setup: 39 s for the toolchain script; run: about 30 minutes (1817 s)
