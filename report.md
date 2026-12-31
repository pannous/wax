# Cloud landing suite: land-cloud-fiftyfourth-facts

## Setup warnings
none

- Branch: land-cloud-fiftyfourth-facts 92392e60 "test: areas for the cloud"; first parent b122173d; main f9d75711
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: check foreign functions_calls hello letters modules native optional
- Areas run: check foreign functions_calls hello letters modules native optional (all ran; no NOT RUN, no INCOMPLETE)
- Baseline: f9d75711, 61 minutes old: 6771 ✓, 273 ✗ in 504 tests (full suite)
- This run: wax tests: 581 ✓, 4 ✗, 3 ⊘ skipped in 11 tests, 1976 s

## Newly failing (1)
- ✗ the console keeps an enum: got green  (wax/test_native.sh; baseline has it ✓)

Red in this run and already red in the baseline (3): the two optional tests in test_optional_wanted.wax (half/ø), "a compiled module and the program using it share the values of a file both use" (test_modules).

## Newly passing: 0
## NEW lines (file not in baseline): 0
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-4454b81d77d5b162, 8.0M)
- Setup: ~6 min (toolchain + hello); run: ~33 min
