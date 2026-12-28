# Cloud landing suite: land-cloud-try-except-fallback

## Setup warnings
none

- Branch: land-cloud-try-except-fallback, 98b0203, "chore: cloud run of try-except-fallback on main"; first parent 7a5eb09; origin/main 336ac72
- Areas: from the commit (`cloud-areas:`), not the whole suite. Areas asked: errors errors_wanted try_wanted optional_wanted rules. Areas run: the same five (result files for all five exist).
- Baseline: d15daec, 3 hours ago, "6429 ✓, 288 ✗, 23 ⊘ skipped in 501 tests" (full suite)
- This run: wax tests: 129 ✓, 3 ✗, 0 ⊘ skipped in 6 tests, 286 s (hello: 13 ✓ in 9 s)
- NEWLY FAILING: none (the 3 red lines are all red in the baseline too)
  - ✗ a plain result type that can answer ø is read as optional, with a warning: got this gives ø, the function says it gives int: (), expected it compiles
  - ✗ def half(x: int) as int { if x < 0 { return ø }; x / 2 }: got this gives ø, the function says it gives int: (), expected it compiles
  - ✗ effects of a function that can fail name Fail, try removes it: got line 11:89: effects of divided: nothing calls it and x may be int or float or exact: write their types…
- NEW lines (test file not in the baseline): 0
- NEWLY PASSING vs baseline: 0 by name. The run's own note says "test_errors_wanted.wax: try X except Y is the same fallback" is fixed, green now (known red in test/reds.txt).
- Native wax built: yes (hello green). Compiler packed: yes, wax1-e48739efdc3d0ea0 (7.2M).
- Setup: 36 s. Run: ~5 min.
