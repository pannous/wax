# Cloud landing suite: land-cloud-twelve

## Setup warnings
none

Branch: land-cloud-twelve, 72b5c5f "test: the checker in wasm, the axioms and a function name of one value, together"; first parent 2db2529; main 2db2529.
Areas: from the commit's cloud-areas line (hello functions language_proof checker_proof). Areas asked = areas run (hello, functions, language_proof, checker_proof); nothing NOT RUN.
Baseline: main test/results.txt at c90a841 (5 hours old), whole suite: 6444 ✓, 289 ✗ in 501 tests.
This run: wax tests: 326 ✓, 4 ✗, 0 ⊘ skipped in 9 tests, 5443 s.

NEWLY FAILING (1):
✗ a function that gives nothing is no map's, at the user's line (wax/test_functions.wax): got [no, yes], expected [yes, yes]

Other 3 reds are known reds listed in main's test/reds.txt (test_functions_wanted.wax: square_english, add_to after "to", English To definition).
NEW lines: 0. Newly passing: none among the asked areas (language_proof, checker_proof green).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-dc90e231a0ab6da1, 7.8M).
Setup: 41 s. Run: ~90 min (checker_proof's lean compiles dominated; the first run's stdout was clobbered by an accidental second launch, the summary was taken from data/wax-tests/summary.txt).
