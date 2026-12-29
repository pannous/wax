# Landing suite: land-cloud-nested-hint

## Setup warnings
none

- Branch: land-cloud-nested-hint, 54f5897, "test: nested braceless hint and format"
- First parent: ea8a1c8; main: 6b051aa
- Areas: cloud-areas line (hello operators functions functions_calls rules as_page samples theory reader), not the whole suite
- Areas asked: hello operators functions functions_calls rules as_page samples theory reader; Areas run: the same (43 test files)
- Baseline: c3c3cc1 75 minutes ago (full suite)
- This run: wax tests: 1122 ✓, 120 ✗, 3 ⊘ skipped in 43 tests, 3199 s; failed: test_functions_wanted.wax w
- Baseline: wax tests: 6568 ✓, 287 ✗, 23 ⊘ skipped in 502 tests, 12255 s; failed: test_R_wanted.wax test_a
- NEWLY FAILING: none (all 120 red names also red in the baseline)
- NEW lines (test files absent from baseline): none seen
- Newly passing: 7 by name match against ran test sources (rough, the baseline has no per-file markers):
✗ a function that gives nothing is no map's, at the user's line
✗ a universe never holds itself
✗ law double_even(n: nat): Even(double(n)) :=
✗ levels do not include each other
✗ result
✗ type of a value
✗ type rational = quotient(fraction, same_value)
- Two tests flagged "fixed, green now" by the run: wax/test_theory.wax (the axioms a law rests on), wax/test_theory_verify.wax (a proposition implies itself by the function giving its proof)
- Native wax built: tree's wax present; hello green (13 ✓)
- Compiler packed: yes (wax1-76231f322ab3bf5d, 7.8M)
- Setup: 36 s; run: ~53 min
