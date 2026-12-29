# Cloud landing suite: land-cloud-after-third-whole

## Setup warnings
none

- Branch: land-cloud-after-third-whole 05a0c28 "test: the whole suite on the third batch, behind the second"; first parent 37af999; main ee3091e
- Areas: whole suite (no cloud-areas line). Areas asked: none; Areas run: all (502 tests, no NOT RUN)
- Baseline: ee3091e0 (3 hours ago) chore: wax full suite
  - base: wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11403 s
  - new:  wax tests: 6547 ✓, 289 ✗, 23 ⊘ skipped in 502 tests, 11575 s
- NEWLY FAILING (3, by test name):
  ✗ Lean takes every module about the checker, no theorem left open
  ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
  ✗ a function that gives nothing is no map's, at the user's line
  Details (from results):
  - Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:2:0: error: import followed failed, environment already contains 'Language.Kernel.onward' from maps
  - a finished call of the checker's emitted functions ...: got program_compiles rests on Classical.choice, Quot.sound, propext
  - a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]
- NEW lines (test file not in baseline): 0
- NEWLY PASSING (3):
  ✗ emit-infers-type
  ✗ test_words_wanted.wax compiled and ran
  ✗ try X except Y is the same fallback
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (/tmp/build.tar.xz, 7.8M)
- Setup: 33 s; run: ~193 min (11575 s)
- Samples folder present.
