INCOMPLETE: native (test_native.sh skipped by the runner: nothing under its paths changed since origin/main)

# Landing suite: land-cloud-format-refuses-more

## Setup warnings
none

- Branch: land-cloud-format-refuses-more 25f458d "test: wax format reads a file as its check does"; first parent f98eedc; main d15daec
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: comments_page direct_run_proof_steps format_wanted functions_calls hello lists lists_page native precedence_page reader reflection reflection_page reflection_wanted rules samples 
- Areas run: all but native (NOT RUN: test_native.sh)
- Baseline: d15daec, 53 minutes old, 6429 ✓, 288 ✗ (whole suite)
- This run: wax tests: 582 ✓, 1 ✗, 3 ⊘ skipped in 17 tests, 2215 s; failed: test_reflection_wanted.wax
- NEWLY FAILING: none. The single ✗ (f.name, test_reflection_wanted) is red in the baseline too: "got line 26:18: nothing defines name, neither as a function nor as a field of function ... expected it compiles".
- NEW lines: 0. Newly passing: none found among the files that ran (the 285 raw comm count covers files not run).
- Native wax built: yes (hello green). Compiler packed: yes (wax1-1c477e68b666c56a, 7.2M).
- Setup: 36 s; run: ~37 min
