# Cloud landing suite: land-cloud-after-release-4

## Setup warnings
none

- Branch: land-cloud-after-release-4 53a3d170 test: the whole suite on everything that waits for the tag, the proofs with it
- First parent: 2a82ca46; main: bad3e8ee
- Areas asked: (none); Areas run: whole suite (no cloud-areas line)
- Baseline: ee3091e0 (2 hours old) wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11403 s; failed: test_R_wanted.
- This run: wax tests: 6530 ✓, 294 ✗, 23 ⊘ skipped in 502 tests, 11202 s; failed: test_R_wanted.
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (8 MB). Setup ~502 s; run ~190 min (11202 s summed test time). Samples present.

## NEWLY FAILING (8)
- ✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:2:0: error: import followed failed, environment already contains 'Language.Kernel.onward' from maps, expected 
- ✗ Lean takes every module, no theorem left open: got ./beginning.said:beginning.lean:25:8: error: (kernel) declaration type mismatch, 'Language.Wasm.leaves_some' has type
- ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
- ✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got level_same_in_wasm rests on Classical.choice, Quot.sound, propext
- ✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]
- ✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext
- ✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning.lean:25:8: error: (kernel) declaration type mismatch, 'Language.Wasm.leaves_some' has type
- ✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got   hashed(text, int) → int

## NEW lines (test file not in baseline): none identified

## NEWLY PASSING (3)
- ✗ emit-infers-type
- ✗ test_words_wanted.wax compiled and ran
- ✗ try X except Y is the same fallback
