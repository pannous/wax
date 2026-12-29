# Cloud landing suite: land-cloud-sessions

## Setup warnings
none

Branch: land-cloud-sessions 1fdc4713 "test: the checker's sessions down to wasm"; first parent 6cfd108a; origin/main 6a124970.
Areas: from the commit's `cloud-areas:` line (not the whole suite).
Areas asked: checker_proof language_proof
Areas run: checker_proof language_proof (both have result files)
Baseline: main test/results.txt, commit e5305cbf, 2 hours old (whole suite 6539 ✓, 287 ✗); it holds no line of test_checker_proof.sh or test_language_proof.sh, so the red lines below count as new test-file lines, not comparable regressions.
Summary: wax tests: 51 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 4916 s (hello: 13 ✓, 0 ✗)

NEWLY FAILING (both in wax/test_checker_proof.sh, a file absent from the baseline, so NEW):
- ✗ Lean takes every module about the checker, no theorem left open: got ./beginning.said:beginning.lean:38:69: error: Tactic `decide` proved that the proposition, expected ...
- ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext / runtime_compiles rests on Classical.choice, Quot.sound, propext / checker_in_wasm is not checked: one before it failed, expected program_compiles rests on Classical.choice, Quot.sound, propext / runtime_compiles rests on Classical.choice, Quot.sound, propext ...
  (the second follows from the first: checker_in_wasm was not checked because an earlier module failed)
NEW lines by file: wax/test_checker_proof.sh 2 red. wax/test_language_proof.sh: all green.
Newly passing: 0
Native wax built: yes (hello green; the tree's compiler built)
Compiler packed: yes, wax1-a7e3b3c92deb4b14, /tmp/build.tar.xz 7.9M
Setup: 31 s toolchain. Run: about 82 minutes (checker_proof alone took 3775 s).
