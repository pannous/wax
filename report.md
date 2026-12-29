INCOMPLETE: verify (no test of that name: run.sh says 'no test of verify'; the run went on with the other areas)
# Cloud landing suite: land-cloud-unused-pure-value
## Setup warnings
none
- Branch: land-cloud-unused-pure-value 1d21474 test: unused pure value; first parent 7dba3c5; main ee3091e
- Areas: from the commit's cloud-areas line (not whole suite)
Areas asked: as_page callbacks check direct_run_proof_steps effects functions functions_calls hello law_runs laws loops mutability mutable_page operators proof rules samples signal signals theory variable verify 
Areas run: all asked except verify (63 tests)
- Baseline: ee3091e, 3 hours old (full suite, hourly)
- This run: wax tests: 1399 ✓, 156 ✗, 3 ⊘ skipped in 63 tests, 3559 s; failed: test_effects_want
- Baseline: wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11403 s; failed: test_R_wanted. (full suite, not comparable in counts)
- NEWLY FAILING: none (0)
- NEW lines (test file not in baseline): none identified (baseline has no per-file markers; compared by test name)
- NEWLY PASSING (red in baseline, ✓ here): 2: a universe never holds itself; levels do not include each other
- Red here: 156, all already red in the baseline
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-01a0d2a1b86c99a5, 7.2M)
- Setup: ~663 s incl. hello and pack; run: ~60 min
- Note: a stray extra run of rules+operators happened earlier by my mistake (3 ✗ in test_operators_wanted, same as baseline); its results were discarded.
