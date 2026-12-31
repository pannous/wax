# Cloud landing suite: land-cloud-tool-read-12

## Setup warnings
none

- Branch: land-cloud-tool-read-12, f8b56fa3, "test: the cloud's run of tool-read-12"; first parent 76cece20; main 33b82a72
- Areas: from the commit line `cloud-areas: checker_proof language_proof`
- Areas asked: checker_proof language_proof
- Areas run: checker_proof language_proof (both ran, both have result files)
- Baseline: dd002240, 24 minutes old (full suite 6819 ✓, 272 ✗, 23 ⊘ in 505 tests). It holds no lines of test_checker_proof.sh or test_language_proof.sh, so every red line of these files counts as NEW.
- This run: `wax tests: 34 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 4475 s; failed: wax/test_checker_proof.sh`
- NEWLY FAILING (vs baseline): none comparable (no baseline lines for these files)
- NEW red lines (2, both in test_checker_proof.sh):
  - ✗ test_checker_proof.sh exited 137
  - ✗ test_checker_proof.sh ran to its end: got stopped after 56 minutes, guarded.sh: killed a runaway: it took 9.4 GB, past the cap of 9 GB. The tree took it together, no process past the cap alone (8 processes; the largest, 7.6 GB: lean -R . -o tool_loaded.olean tool_loaded.lean)
  - The checker_proof file ended with 1 ✓ before the kill; the memory kill came from Lean building tool_loaded.olean (possible cloud-sandbox memory limit rather than a test failure).
- test_language_proof.sh: 33 ✓, 0 ✗
- Newly passing: 0
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-5b76599cdffcb270, 8.4M)
- Setup: ~39 s; run: ~75 min (4475 s)
