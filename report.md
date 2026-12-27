# Landing suite: land-cloud-simplify-provers-2

## Setup warnings
none

- Branch: land-cloud-simplify-provers-2 @ c1e65fc "refactor: the provers say each thing once"
- First parent: 1bf7477; main: 1bf7477
- Areas: from the commit's cloud-areas line (38 areas, not the whole suite)
- Areas asked: 38 (copied from the commit); Areas run: all 38 had result files (none NOT RUN)
- Baseline: 021e2af (2 hours ago) chore: wax full suite — 6295 ✓, 309 ✗, 23 skipped in 499 tests
- This run: wax tests: 699 ✓, 136 ✗, 0 skipped in 38 tests, 4392 s
- Native wax built: yes (tree compiler wax1-1db75b80fe273119 built). Compiler packed: yes (5.8M)
- Setup: 42 s; run: ~73 min

Note: the baseline is the whole suite, so the comparison is by test name over all of main's red lines; 133 of this run's 136 red lines are also red on main, 174 baseline reds are not in this run (they belong to tests not run, so they are not "newly passing").

## NEWLY FAILING (3)
- ✗ a law whose proof module is left out is Untested
- ✗ test_certificates.sh exited 137
- ✗ test_certificates.sh ran to its end
- ✗ a law whose proof module is left out is Untested: got "double_even: Proved", expected "double_even: Untested" (test_proof_refusals_wanted.wax)
- test_certificates.sh: guarded.sh killed a runaway after 3600 s (exit 137), the whole script's cap
 
NEW lines (file not in baseline): none identified.
Newly passing: not measurable (areas run).
