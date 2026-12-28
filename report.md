# Cloud landing suite: land-cloud-simplify-lists-2

## Setup warnings
none

- Branch: land-cloud-simplify-lists-2, cb436ac, "chore: two lines laid out as wax format gives them"
- First parent: 5c9793c; main: ad7dbc5
- Areas: from the commit's `cloud-areas:` line (28 areas); Areas asked = Areas run (all 28 ran), nothing under NOT RUN, samples ran (no SAMPLES NOT RUN)
- Baseline: 6899916, 14 hours old: "wax full suite 6281 ✓, 310 ✗, 23 ⊘ skipped in 500 tests" (whole suite; compared by test name)
- This run: wax tests: 923 ✓, 50 ✗, 3 ⊘ skipped in 38 tests, 1630 s
- NEWLY FAILING: none (0). All 50 red names are also red in the baseline.
- NEW lines (test files absent from the baseline): none found
- NEWLY PASSING: 1
  - a proposition implies itself by the function giving its proof (test_theory_verify; run.txt says "fixed, green now")
- Native wax built: hello passed with the tree's compiler (13 ✓); no native build error noted
- Compiler packed: yes, wax1-fc0a829357b32804, 5.8M
- Setup: 29 s; run: ~27 min
- Failing files: test_effects_wanted, test_cli_wanted, test_effects, test_effects_refusals_wanted, test_theory_effects, test_theory_effects_wanted, test_theory_induction, test_theory_overloads, test_theory_verify, test_theory_verify_wanted
