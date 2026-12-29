# Cloud landing suite: land-cloud-checker-in-wasm

## Setup warnings
none

- Branch: land-cloud-checker-in-wasm @ d0fad1e, "test: the checker's module on the changed source"; first parent cc24d20; origin/main 449507e
- Areas: from the commit's `cloud-areas:` line: hello language_proof checker_proof functions (Areas asked = Areas run)
- Baseline: main test/results.txt, commit 988419b, 4 hours old. Baseline: `wax tests: 6444 ✓, 289 ✗, 23 ⊘ in 501 tests, 11403 s` (full suite)
- This run: `wax tests: 318 ✓, 9 ✗, 0 ⊘ skipped in 9 tests, 6866 s`
- Native wax built: hello green (13 ✓). Compiler packed: yes (/tmp/build.tar.xz, 7.8M). Setup ~34 s. Run ~114 min.

## NEWLY FAILING (green in baseline)
- ✗ Lean takes every module about the checker, no theorem left open: got ./program_start.said:program_start.lean:66:128: error: `simp` made no progress
- ✗ a program that has read none of the checker's constants yet makes an environment of the empty world, ...: got environment_started rests on Classical.choice, Quot.sound, propext, sorryAx
- ✗ this program's first statements, evaluated, end in a state these theorems start from: got , expected the program opens where the theorems start: true
- ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
- ✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]
- ✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got program_loaded rests on Classical.choice, Quot.sound, propext

Still red as in baseline (known wanted): 3 in test_functions_wanted.wax (square_english, after to a definition head, English To definition).
NEW lines: 0. NEWLY PASSING: 0. NOT RUN: none.
