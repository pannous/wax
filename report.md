# Cloud landing suite: land-cloud-tool-read-6

## Setup warnings
none

Branch: land-cloud-tool-read-6, f6597f52, "test: the cloud's run of tool-read-6"; first parent be81e6a0; main bfd90095.
Areas: from the commit's `cloud-areas:` line: checker_proof language_proof laws_proof tool_proof.
Areas asked: checker_proof language_proof laws_proof tool_proof
Areas run: checker_proof language_proof laws_proof tool_proof (all four have result files)
Baseline: de771e88, 81 minutes old, "wax full suite 6762 ✓, 276 ✗, 22 ⊘ in 504 tests". It holds no line of these four proof test files, so every red line here counts as NEW, not newly failing.
This run: wax tests: 37 ✓, 3 ✗, 0 ⊘ skipped in 4 tests, 9761 s; failed: wax/test_checker_proof.sh wax/test_tool_proof.sh

NEWLY FAILING (vs baseline): none by name (the baseline holds none of these files).
NEW red lines (3), by file:
- test_checker_proof.sh (2): `exited 137`; `ran to its end: got stopped after 58 minutes, guarded.sh: killed a runaway: it took 9.4 GB, past the cap of 9 GB. The tree took it together, no process past the cap alone (8 processes; the largest, 7.6 GB: lean -R . -o tool_loaded.olean tool_loaded.lean)`
- test_tool_proof.sh (1): `ran to its end: got stopped` (guarded.sh killed `lean -R . -o shipped_code.olean shipped_code.lean` after the 1800 s CPU cap)
All three are resource kills of lean builds (memory cap / CPU cap), not assertion failures; test_language_proof and test_laws_proof are green.
Newly passing: 0 (nothing to compare).
NOT RUN: none. Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-6c9891a6546c4024, 8.2M).
Setup: 37 s. Run: about 163 minutes (the lean builds ran one after another).
