# Cloud landing suite: land-cloud-type-as-function-1

## Setup warnings
none

- Branch: land-cloud-type-as-function-1, 6a9050a "test: areas of type-as-function on main"; first parent 14225cd; main ad7dbc5
- Areas: asked by the commit's cloud-areas line (39 areas, expanding to 67 test files); samples folder present.
- Areas asked: check checker_proof class_page closure_page conversion direct_run_proof_steps each_wanted effects effects_refusals_wanted effects_wanted enum_page functions_calls functions_library functions_page functions_returns functions_wanted inner_functions_page lambda_page lambda_wanted law_runs laws_page list lists lists_page lists_wanted matching_lists proof_page proof_wanted rules samples theory theory_elaborate theory_induction theory_logic theory_proof_steps theory_values theory_verify types types_own 
- Areas run: all asked (every one has a result file); no INCOMPLETE, nothing under NOT RUN.
- Baseline: main test/results.txt, commit 44ee516 (4 minutes old): wax tests: 6417 ✓, 300 ✗, 23 ⊘ skipped in 501 tests, 9689 s
- This run: wax tests: 1660 ✓, 151 ✗, 3 ⊘ skipped in 67 tests, 3536 s
- NEWLY FAILING: 0 (every red test name here is also red in the baseline)
- NEW lines (test files absent from baseline): 0 found
- NEWLY PASSING: 4 (red in baseline, green here):
  - a bound no hypothesis gives is not Proved
  - a checked declaration takes an id that is free or holds its promise, and what was declared before stays
  - a universe never holds itself
  - levels do not include each other
- Also printed as "fixed, green now" (known reds now green): wax/test_theory.wax: the axioms a law rests on; wax/test_theory_verify.wax: a proposition implies itself by the function giving its proof
- Native wax built: yes (hello green, 13 ✓, 7 s)
- Compiler packed: yes (wax1-d4658aeadc97bfcf, 5.8M)
- Setup: 29 s; run: ~59 minutes
