# Cloud landing suite: land-cloud-tool-read-18

## Setup warnings
none

- Branch: land-cloud-tool-read-18 02ad80a0 "test: the cloud's run of tool-read-18"; first parent ba9d2c5c; main eb9e9ac0
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: checker_proof. Areas run: checker_proof (wax/test_checker_proof.sh).
- Baseline: main's test/results.txt at 1ed4849b, 2 hours old (full suite). It holds no line for test_checker_proof.sh, so nothing to compare against.
- Summary: wax tests: 1 ✓, 2 ✗, 0 ⊘ skipped in 1 tests, 3331 s (baseline: 6855 ✓, 275 ✗ in 508 tests)
- Hello: green (13 ✓). Native wax built: yes. Compiler packed: yes (wax1-ac840c29fd1c8905, 8.5M).
- Setup 52 s; run about 56 min.

## Red lines (this run)
- test_checker_proof.sh exited 137
- test_checker_proof.sh ran to its end: got stopped after 55 minutes, guarded.sh: killed a runaway: it took 9.2 GB, past the cap of 9 GB. Its runaway process: lean -R . -o shipped_helpers.olean shipped_helpers.lean

The test passed everything up to compiling shipped_helpers.lean, which then went over the 9 GB cap on this 16 GB sandbox and was killed. The cap, not a proof failure, ended it.

NEWLY FAILING: the two lines above are new (no baseline entry for the file). NEW lines: 2 in wax/test_checker_proof.sh. NEWLY PASSING: 0.
NOT RUN: none.
