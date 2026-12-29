# Cloud landing suite: land-cloud-after-second-whole

## Setup warnings
none

- Branch: land-cloud-after-second-whole, fee6ccf "test: the whole suite on the second batch, behind the stack"
- First parent: c5d22e3; main: bad3e8e
- Areas: whole suite (no cloud-areas line). Areas asked: (none), run: all (502 tests)
- Baseline: ee3091e (3 hours old): wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11403 s; failed: test_R_wanted.wax test_a
- This run: wax tests: 6538 ✓, 289 ✗, 23 ⊘ skipped in 502 tests, 12566 s; failed: test_R_wanted.wax test_a

## Newly failing (3)
✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:2:0: error: import followed failed, environment already contains 'Language.Kernel.onward' from maps, expected 
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]

## NEW lines (test files absent from baseline): none found
## Newly passing: 3
✗ emit-infers-type
✗ test_words_wanted.wax compiled and ran
✗ try X except Y is the same fallback

- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-88cbc71ac4d47656, 7.8M)
- Setup: ~38 s toolchain; run 12603 s (~210 min). Samples folder present. NOT RUN: none.
