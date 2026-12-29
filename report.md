# Landing suite: land-cloud-function-joins-no-text

## Setup warnings
none

- Branch: land-cloud-function-joins-no-text, 572f00e, "test: function-joins-no-text in the cloud"; first parent b8442cd; main c3c3cc1
- Areas: from the commit's cloud-areas line (35 areas, 51 test files). Areas asked: 35, areas run: all 35 (each has a result file with ✓/✗ lines). NOT RUN: none.
- Baseline: c3c3cc1, 86 minutes old (full suite 6568 ✓, 287 ✗ in 502 tests)
- This run: 1734 ✓, 39 ✗, 7 ⊘ skipped in 51 tests, 3515 s (≈59 min)
- NEWLY FAILING: none (all 38 distinct red names are also red in the baseline)
- NEW lines (files the baseline lacks): none
- NEWLY PASSING: 2 (a function that gives nothing is no map's, at the user's line; a position proved in range from the loop's bounds leaves no check)
- Failed files: test_functions_wanted, test_markup_wanted, test_optional_wanted, wax/test_guardrails, wax/test_operators_wanted, wax/test_theory_arithmetic, wax/test_theory_verify, wax/test_theory_verify_wanted
- Native wax built: yes (hello green, 13 ✓, 8 s). Compiler packed: yes (wax1-a87cd42bff8682bc, 9.8M)
- Samples: ran, ✓ (1404 s)
- Setup: 52 s
