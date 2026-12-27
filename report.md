# Cloud landing suite: land-cloud-error-passes-through-1

## Setup warnings
none

- Branch: land-cloud-error-passes-through-1, d712d3c, "feature(minor): an Error given to a call that takes none is what the call gives"
- First parent: 67aa4c4; origin/main: 67aa4c4
- Areas: whole suite (no cloud-areas line). Areas asked: (none); Areas run: all 498 test files
- Baseline: 28cd9d7, 2 hours old (baseline summary: 6249 ✓, 311 ✗, 23 ⊘ in 497 tests, 7329 s)
- This run: 6281 ✓, 310 ✗, 23 ⊘ skipped in 498 tests, 9565 s
- Samples folder present (43 entries); test_samples has no result file here (not listed as run)

## NEWLY FAILING (1)
✗ finally runs whatever happens, the try's value stays the result: got line 16:1: no check takes (text, Error or float, int); the nearest:, expected it compiles
(file: test_errors_wanted.wax; passed in baseline)

## NEW lines (test file absent from baseline): none found
## NEWLY PASSING (2)
✗→✓ a parameter that stays meets a result that is a function
✗→✓ wax --sandbox refuses a process

- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-0fa07bceeac5c252, 5.7M)
- Setup 32 s; run about 159 minutes
