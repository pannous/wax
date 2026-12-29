# Cloud landing suite: land-cloud-after-release-5

## Setup warnings
none

- Branch: land-cloud-after-release-5, ac47052, "test: the whole suite on what lands after the tag, without a function's name as one value"
- First parent: cb1f377; main: bad3e8e
- Areas asked: none (no cloud-areas line); areas run: whole suite (502 tests; samples present)
- Baseline: ee3091e (3 hours ago) chore: wax full suite
  - base: wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11403 s
  - this: wax tests: 6532 ✓, 289 ✗, 23 ⊘ skipped in 502 tests, 12666 s; failed: test_R_wanted.wax test_agnostic_wanted.wax test_ampersand_wanted.wax test_app_wanted.wax test_block_wanted.wax test_char_wan
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-d73ecdfc67642bb3, 7.8M)
- Setup 39 s; run 211 min (slow: test_checker_proof's Lean run held ~2 h until the guard killed it)

## NEWLY FAILING (3, by name; most are flaky/timeout-looking)
✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:2:0: error: import followed failed, environment already contains 'Language.Kernel.onward' from maps, expected 
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]

## NEW lines (test file not in baseline): none found
## NEWLY PASSING (3)
✗ emit-infers-type
✗ test_words_wanted.wax compiled and ran
✗ try X except Y is the same fallback

Note: the two checker lines come from test_checker_proof.sh (Lean errors: 'environment already contains Language.Kernel.onward'; 'rests on Classical.choice, Quot.sound, propext'), probably a timeout/kill artifact; the map line changed from base. Failing names equal 287 vs 287 otherwise.
