# Cloud landing suite: land-cloud-proofs-on-stack-8

## Setup warnings
none

- Branch: land-cloud-proofs-on-stack-8, 1f856a9, "test: the runtime namespace on the stack"
- First parent: 5b30c54; main: ee3091e
- Areas asked: checker_proof language_proof (from the commit's cloud-areas line). Areas run: checker_proof language_proof. Complete.
- Baseline: ee3091e (2 hours old, "chore: wax full suite"): wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests
- This run: wax tests: 47 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 5106 s; failed: wax/test_checker_proof.sh
- Native wax: built OK (hello green, 13 ✓). Compiler packed: yes (wax1-d73ecdfc67642bb3, 7.8M). Setup: 36 s. Run: 85 min.

## Newly failing (the baseline holds no ✗ line for these files)
✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:27:39: error: Tactic `decide` proved that the proposition, expected
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext / runtime_compiles rests on Classical.choice, Quot.sound, propext / declared_in_wasm, promise_in_wasm, inductive_in_wasm, quotients_in_wasm each rests on Classical.choice, Quot.sound, propext, sorryAx (expected: no sorryAx)

NEW lines: 0. Newly passing: 0. test_language_proof.sh: all 32 ✓.
