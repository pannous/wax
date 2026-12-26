# Landing suite: land-cloud-field-parameters

## Setup warnings
none

Areas asked: language_proof theory (from the commit's cloud-areas line)
Areas run: language_proof theory (all 29 test files, each with a result)
Branch: land-cloud-field-parameters c5d42a6 "fix: a field of a value asks for all its type's parameters"; first parent 381efe3; origin/main 381efe3.
Baseline: main test/results.txt, commit 2774006 (2 minutes old): 6055 ✓, 339 ✗, 20 ⊘ in 487 tests (whole suite).
This run: wax tests: 546 ✓, 118 ✗, 0 ⊘ skipped in 29 tests, 3123 s (test_language_proof.sh alone took 3015 s).

NEWLY FAILING (1):
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 98 unasked, 653 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
(test_theory_arithmetic.wax; the run flagged it as a regression, red and not in test/reds.txt)

NEW lines (test file absent from baseline): 0
NEWLY PASSING: the 20 theory/language_proof reds listed in the baseline's failed list are mostly still red; the 118 reds otherwise match baseline names.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-118ecae082fca848, 5.0M). Setup: 39 s. Run: ~52 min.
