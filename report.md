# Cloud landing suite: land-cloud-shipped-3

## Setup warnings
none

- Branch: land-cloud-shipped-3, 17d8ada4, "test: the cloud's run of shipped-3"; first parent de811333; origin/main 4bca12b8
- Areas: from the commit's cloud-areas line. Areas asked: checker_proof language_proof laws_proof. Areas run: the same three (all have result files).
- Baseline: 7538b473 (2 minutes old), full suite 6583 ✓, 287 ✗ in 502 tests; it holds no line for these three test files.
- This run: wax tests: 32 ✓, 4 ✗, 0 ⊘ skipped in 3 tests, 7062 s; failed: wax/test_checker_proof.sh wax/test_laws_proof.sh
- guarded.sh killed one runaway: lean program_part_4 passed the 9 GB cap (11 processes, 7.3 GB largest). The likely cause of the first red line below.

## NEWLY FAILING (the baseline has no red line for these files; same-name lines pass there)
✗ test_checker_proof.sh ran to its end: got stopped
✗ Lean takes every module, no theorem left open: got ./laws.said:laws.lean:9:0: error: the export holds no "+ (int, int) -> int", expected
✗ each run that ends gives the value of the kernel's own function, so a proven law holds of any two runs: got laws.lean:9:0: error: the export holds no "+ (int, int) -> int"
✗ so do the finished calls of the emitted wasm: mirrored twice, a tree is the one it was: got laws_in_wasm is not checked: one before it failed, expected Agrees.answers rests on Classical.choice, Quot.sound, propext

NEW lines (file absent from baseline): 0 ✗ lines apart from the above
test_language_proof.sh: all ✓. 
NEWLY PASSING: 0
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-0706eae084de3983, 8.0M)
- Setup: 422 s; run: 117 minutes
