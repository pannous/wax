# Landing suite: land-cloud-eleventh-theory-2

## Setup warnings
none

- Branch: land-cloud-eleventh-theory-2, a244657, "test: the names for repeated phrases, the other areas of the theory"
- First parent: 89d79b1; main: 6b051aa
- Areas: cloud-areas line (areas run, not the whole suite)
- Areas asked: check dynamic effects enum_page functions functions_calls map_helpers maps_page optional_page return_page rules theory theory_effects theory_induction theory_measures theory_nested theory_overloads theory_statements theory_values 
- Areas run: all of them (every asked area has a result file); NOT RUN: none
- Baseline: 7538b47, 11 minutes old, full suite 6583 ✓, 287 ✗ in 502 tests
- This run: wax tests: 1289 ✓, 136 ✗, 0 ⊘ skipped in 48 tests, 3263 s
- NEWLY FAILING: none (136 red lines in this run, all red in the baseline too)
- NEW lines (test files the baseline lacks): none
- NEWLY PASSING: 4
  - a function that gives nothing is no map's, at the user's line
  - a position proved in range from the loop's bounds leaves no check
  - a universe never holds itself
  - levels do not include each other
- The run itself also listed two tests as fixed and green now: wax/test_theory.wax "the axioms a law rests on", wax/test_theory_verify.wax "a proposition implies itself by the function giving its proof" (test/reds.txt can drop them).
- Native wax built: hello was green, so the installed wax ran it (no build errors noted)
- Compiler packed: yes, wax1-5b6098b05c4e7fb4 (7.8M)
- Setup: 42 s; run: about 54 minutes
