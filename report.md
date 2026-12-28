# Cloud landing suite: land-cloud-function-values-equal
## Setup warnings
none

Branch land-cloud-function-values-equal, 214b5be "chore: cloud run of function-values-equal on main"; first parent 892ccd5; main 7293cbc.
Areas: cloud-areas line present (asked: equality equality_page equality_wanted events function_pointer_wanted functions functions_calls functions_library functions_page list lists proof_refusals_wanted tasks theory_elaborate ); areas run = those (22 test files incl. siblings). Areas asked = areas run, nothing missing.
Baseline: 7293cbc, 62 minutes old: 6429 ✓, 288 ✗ in 501 tests.
This run: wax tests: 694 ✓, 45 ✗, 0 ⊘ skipped in 22 tests, 684 s; failed: test_equality_wanted.wax test_functions_wanted.wax

NEWLY FAILING (1):
✗ wax/test_functions.wax: two instances holding the same function are equal, one holding another is not
(also listed by the run as a regression, red and not in test/reds.txt)
NEW lines: 0. Newly passing vs baseline (area files only, approx): wax/test_proof_refusals_wanted.wax "an axiom is reported" (fixed, green now).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (7.2M). Setup 49 s; run ~11.4 min (684 s).
