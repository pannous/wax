# Cloud landing suite: land-cloud-axioms-three

## Setup warnings
none

Branch: land-cloud-axioms-three, b9da7df "test: three Lean modules are read at once"; first parent 14ef206; main 6899916.
Areas: from the commit's `cloud-areas:` line (not the whole suite).
Areas asked: checker_proof hello
Areas run: checker_proof hello (both ran)
Baseline: 6899916 (6 hours old) full suite: 6281 ✓, 310 ✗ in 500 tests. The baseline holds no checker_proof lines, so both red lines below are NEW (wax/test_checker_proof.sh: 2).
This run: wax tests: 13 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 907 s; failed: wax/test_checker_proof.sh

Newly failing (NEW, test file not in baseline):
- ✗ test_checker_proof.sh exited 137
- ✗ test_checker_proof.sh ran to its end: got stopped after 14 minutes, guarded.sh: killed a runaway: it took 9.1 GB, past the cap of 9 GB. The tree took it together, no process past the cap alone (10 processes; the largest, 4.1 GB: lean -R . -o matching.olean matching.lean)

Likely cause: the Lean modules of checker_proof exceed the 9 GB memory cap in the cloud sandbox (several lean processes at once; the branch commit is "three Lean modules are read at once").
Newly passing: 0. NOT RUN: none. hello: green (13 ✓).
Native wax built: yes (hello green). Compiler packed: yes (wax1-9836b6683d14374b, 7.1M).
Setup: 31 s. Run: ~15 minutes.
