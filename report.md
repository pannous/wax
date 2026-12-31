INCOMPLETE: checker_proof ran but was killed at the memory cap (no clean verdict)
# Landing suite: land-cloud-tool-read-11
## Setup warnings
none
Branch: land-cloud-tool-read-11 98abb1c8 'test: the cloud's run of tool-read-11'; first parent: unavailable (fetch --deepen failed); main: 33b82a72
Areas asked: checker_proof (cloud-areas line). Areas run: checker_proof
Baseline: f9d75711 2 hours ago (full suite, holds no checker_proof file): 6771 ✓, 273 ✗ in 504 tests
Summary: wax tests: 1 ✓, 2 ✗, 0 ⊘ skipped in 1 tests, 3324 s
Red (no baseline entry, so NEW):
- wax/test_checker_proof.sh: test_checker_proof.sh exited 137
- wax/test_checker_proof.sh: ran to its end: got stopped after 55 minutes, guarded.sh: killed a runaway: it took 9.0 GB, past the cap of 9 GB (largest: lean -R . -o tool_loaded.olean tool_loaded.lean, 7.3 GB)
All other checks in the file passed before the kill. Likely cloud memory cap, not necessarily a branch bug.
Newly passing: n/a. Native wax built: hello green. Compiler packed: yes (8.4M). Setup 33 s; run 55 min.
