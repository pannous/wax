# Cloud landing suite: land-cloud-simplify-provers-3

## Setup warnings
none

- Branch: land-cloud-simplify-provers-3 @ c48693a, "refactor: the provers say each thing once"
- First parent: 1bf7477; origin/main: 1bf7477
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: proof_refusals_wanted theory_induction theory_verify theory_verify_wanted
- Areas run: the same four (all four result files present, each with ✓/✗ lines)
- Baseline: 021e2af, 3 hours ago: "wax full suite 6295 ✓, 309 ✗, 23 skipped in 499 tests"
- This run: wax tests: 242 ✓, 25 ✗, 0 ⊘ skipped in 4 tests, 1499 s
- NEWLY FAILING: none. All 25 red test names also fail in the baseline.
- NEW lines (test file absent from baseline): none
- NEWLY PASSING: not counted. The baseline's lines carry no file, so an areas run can't attribute them.
- Red tests (25, same as baseline):
  - wax/test_proof_refusals_wanted.wax
  - wax/test_theory_induction.wax
  - wax/test_theory_verify.wax
  - wax/test_theory_verify_wanted.wax
- Native wax built: the tree's wax was not reported as failing, and hello was green (13 ✓, 9 s).
- Compiler packed: yes (wax1-d46de627eda048bf, 5.8M)
- Setup: 44 s; run: about 25 min
