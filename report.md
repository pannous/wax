# Landing suite: land-cloud-function-values-equal-2

## Setup warnings
none

- Branch: land-cloud-function-values-equal-2, 84f4c2b "chore: cloud run of function-values-equal on main"; first parent 26e40ee; main 7293cbc
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: equality equality_page equality_wanted events function_pointer_wanted functions functions_calls functions_library functions_page list lists proof_refusals_wanted tasks theory_elaborate 
- Areas run: all of them (every asked area has a result file; hello also ran); NOT RUN: none
- Baseline: main test/results.txt, 7293cbc, 63 minutes old: 6429 ✓, 288 ✗ in 501 tests
- This run: wax tests: 696 ✓, 44 ✗, 0 skipped in 22 tests, 746 s
- NEWLY FAILING: none (all 44 red test names are also red in the baseline; failing files: test_equality_wanted, test_functions_wanted, wax/test_proof_refusals_wanted, wax/test_theory_elaborate, wax/test_theory_elaborate_wanted)
- NEW lines (files not in baseline): none seen
- NEWLY PASSING: at least 1 reported by the run ("wax/test_proof_refusals_wanted.wax: an axiom is reported", fixed, green now; test/wax/run.sh --known records it in test/reds.txt)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-eac0d19e2d259793, 7.2M)
- Setup: 1112 s total incl. hello; run: ~12.5 min
