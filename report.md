# Cloud landing suite: land-cloud-shipped-2

## Setup warnings
none

- Branch: land-cloud-shipped-2, 9aed95d8, "test: the shipped tool's functions read in counted parts, and linked instances run as one"
- First parent: af0aae7c; origin/main: 4bca12b8
- Areas asked: checker_proof language_proof (from the cloud-areas line); areas run: checker_proof language_proof. Not the whole suite.
- Baseline: e5305cbf (5 hours old), full suite 6539 ✓, 287 ✗ in 502 tests. These proof files are all green there.
- This run: wax tests: 28 ✓, 5 ✗, 0 ⊘ skipped in 2 tests, 3170 s
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-a7e3b3c92deb4b14, 8.0M).
- Run: about 53 minutes. Setup: not timed.

## NEWLY FAILING (5)
✗ Lean takes every module, no theorem left open: got ./program_loaded.said:program_loaded.lean:156:14: error: Tactic `rfl` failed: The left-hand side, expected 
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got , expected level_same_in_wasm rests on Classical.choice, Quot.sound, propext
✗ test_checker_proof.sh ran to its end: got stopped
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got program_loaded rests on Classical.choice, Quot.sound, propext

(The baseline holds the test_checker_proof.sh "ran to its end" line neither as ✓ nor ✗; here it failed with "stopped".)

## NEW lines: none. NEWLY PASSING: 0. NOT RUN: none.
