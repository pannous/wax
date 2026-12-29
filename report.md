# Cloud landing suite: land-cloud-names-one-value-3

## Setup warnings
none

- Branch: land-cloud-names-one-value-3, bd9be08 "test: a function's name is one value, with the runtime's own constants"; first parent 0df7435; main 449507e.
- Areas: cloud-areas line present: hello language_proof checker_proof functions. Areas asked = areas run (hello, language_proof, checker_proof, functions). Note: the trigger named land-cloud-unused-pure-value-count4, which already had cloud-results; this newest unclaimed branch was run instead.
- Baseline: 4428dad, 5 hours old (main test/results.txt; it has 6444 ✓, 289 ✗ in 501 tests).
- This run: wax tests: 321 ✓, 9 ✗, 0 ⊘ skipped in 9 tests, 6295 s
- Native wax built: not reported as failing (hello green, 13 ✓). Compiler packed: yes (/tmp/build.tar.xz, 7.8M).
- Setup 41 s; run ~105 min (checker_proof / language_proof Lean runs dominate).

## NEWLY FAILING (not in baseline reds)
✗ Lean takes every module about the checker, no theorem left open: got ./program_start.said:program_start.lean:66:128: error: `simp` made no progress, expected 
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]
✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start: got environment_started rests on Classical.choice, Quot.sound, propext, sorryAx
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got program_loaded rests on Classical.choice, Quot.sound, propext
✗ this program's first statements, evaluated, end in a state these theorems start from: got , expected the program opens where the theorems start: true

Of the 9 reds, 3 others (test_functions_wanted lines etc.) are also in baseline. These 6 are red here though the baseline holds them green (the Lean-based ones say "rests on Classical.choice, Quot.sound, propext" / "simp made no progress"; may be the cloud Lean environment or the branch).

## NEW lines (test file absent in baseline): none
## NEWLY PASSING: none within the files run
## NOT RUN: none
