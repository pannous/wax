# Cloud landing suite: land-cloud-open-promises

## Setup warnings
none

- Branch: land-cloud-open-promises, 8f36707, "test: the checker's theorems over the kernel that types each text operation"
- First parent 7fb6bce; main 6899916
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: checker_proof hello language_proof own_promise text_row
- Areas run: checker_proof hello language_proof own_promise text_row (all five have result files)
- Baseline: 6899916, 3 hours old (full suite): `6281 ✓, 310 ✗, 23 ⊘ in 500 tests`; it holds no checker_proof failure line
- This run: `wax tests: 58 ✓, 2 ✗, 0 ⊘ skipped in 5 tests, 4034 s; failed: wax/test_checker_proof.sh`

## NEWLY FAILING
- ✗ test_checker_proof.sh exited 137
- ✗ test_checker_proof.sh ran to its end: got stopped after 33 minutes, guarded.sh: killed a runaway: it took 9.0 GB, past the cap of 9 GB. The tree took it together, no process past the cap alone (8 processes; the largest, 6.7 GB: lean -R . -o checker_constants.olean checker_constants.lean)

(The cause is memory: lean on checker_constants.lean passed the 9 GB cap in this sandbox.)

## NEW lines: none (apart from the above). NEWLY PASSING: 0.
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-d512c2209a1730c4, 7.1M)
- Setup: 31 s; run: about 67 minutes (4034 s)
