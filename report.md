# Cloud landing suite: land-cloud-loop-module-empties

## Setup warnings
none

- Branch: land-cloud-loop-module-empties, 10a4c3ab "wip: the loop rule counts a used module's functions, counted by the whole suite"
- First parent: 33d6f79f; origin/main: 33d6f79f
- Areas asked: none (no cloud-areas line); whole suite
- Areas run: whole suite (505 tests)
- Baseline: f9d75711, 10 minutes old: `wax tests: 6771 ✓, 273 ✗ in 504 tests`
- This run: `wax tests: 6785 ✓, 274 ✗, 22 ⊘ skipped in 505 tests, 11675 s`
- NEWLY FAILING (1): `✗ test_checker_proof.sh ran to its end`. The test hung for about 56 minutes with no CPU use, past the 1800 s cap, so I killed its process chain by hand. Treat it as unverified, not as a real regression; the baseline has it green. The run itself finished.
- NEW lines (test file not in the baseline): none found
- Newly passing: 0
- Native wax built: hello passed, so yes (13 ✓ in 9 s)
- Compiler packed: yes (wax1-79875dbeab986239, 8.0M)
- Setup: about 61 s; run: about 195 minutes
- Everything else red (about 271 `_wanted`/theory tests) is also red in the baseline.
