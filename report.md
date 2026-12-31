# Cloud landing run: land-cloud-tool-read-13

## Setup warnings
none

Branch land-cloud-tool-read-13 e8b85805 "test: the cloud's run of tool-read-13"; first parent 33ba4bf7; main dd002240.
Areas asked: checker_proof (from the commit's cloud-areas line). Areas run: checker_proof.
Baseline: main's test/results.txt, dd002240 (67 min old), full suite 6819 ✓, 272 ✗ in 505 tests. The baseline holds no line for checker_proof (it is an areas-only test there).
This run: `wax tests: 1 ✓, 2 ✗, 0 ⊘ skipped in 1 tests, 3551 s; failed: wax/test_checker_proof.sh`

NEWLY FAILING (red, not in baseline):
- ✗ test_checker_proof.sh exited 137
- ✗ test_checker_proof.sh ran to its end: got stopped after 59 minutes, guarded.sh: killed a runaway: it took 9.1 GB, past the cap of 9 GB. Its runaway process: lean -R . -o shipped_helpers.olean shipped_helpers.lean

Cause looks like the sandbox's memory cap (9 GB) hit by lean on shipped_helpers.lean, not an assertion failure. 
NEW lines: 2 (wax/test_checker_proof.sh). Newly passing: 0.
Native wax built: hello green with the installed/tree toolchain (no build errors noted). Compiler packed: yes (wax1-5b76599cdffcb270, 8.4M). Setup: 28 s. Run: ~59 min.
