INCOMPLETE: native (the runner skipped test_native.sh: nothing under its paths changed since origin/main)

# Landing suite: land-cloud-joined-thirtyfive

## Setup warnings
none

- Branch: land-cloud-joined-thirtyfive @ 9ebb306 "chore: cloud run of the list text and wax dev serving at once"; first parent 9d106f8; main e693bd3
- Areas asked: dev dev_wanted errors list native serve site types (from the commit's cloud-areas line)
- Areas run: serve site dev dev_wanted types list errors (12 test files); NOT RUN: native
- Baseline: ae7c959 (59 min old) wax tests: 6282 ✓, 309 ✗, 23 ⊘ in 498 tests (whole suite)
- This run: wax tests: 224 ✓, 2 ✗, 0 ⊘ skipped in 12 tests, 737 s; failed: test_errors_wanted.wax
- NEWLY FAILING: none (both red lines are also red in the baseline):
  - ✗ try X except Y is the same fallback: got line 8:1: no check takes (text, Error or float, int); the nearest:, expected it compiles
  - ✗ effects of a function that can fail name Fail, try removes it: got line 11:89: effects of divided: nothing calls it and x may be int or float or exact: write their types, `divided(x: int)`...
- NEW lines: 0
- NEWLY PASSING: 0 among the files that ran (the baseline holds the whole suite, so a raw diff is not meaningful)
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (wax1-f403911495b49746, 5.8M)
- Setup: ~39 s; run: ~12 min (737 s)
