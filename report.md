# Cloud landing suite: land-cloud-third-remainder

## Setup warnings
none

Branch: land-cloud-third-remainder, 1d93d83 "test: remainder-at-once and tail-loops-out-of-line behind the third batch"; first parent 3cfccda; main 449507e.
Areas: from the commit's `cloud-areas:` line (44 areas), not the whole suite.
Areas asked: 44 (/tmp/asked.txt: hello native lists samples ... verified_build). Areas run: 62 test files ran (the run printed "checks of 62 tests"). Not cross-checked file by file: area names map to several test files; no test file reported missing.
Baseline: 971334a, 4 hours old: `wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11403 s`.
This run: `wax tests: 1788 ✓, 118 ✗, 6 ⊘ skipped in 62 tests, 8502 s`.

## Newly failing (1)
✗ a law is proved with its remainder and its quotient in either order: got [0, 1], expected [1, 1]  (wax/test_theory_verify.wax; the run lists it as "red and not in test/reds.txt")

## NEW lines
0 (no failing line of a file absent from the baseline)

## Newly passing
170 by name, but the baseline covers the whole suite (501 tests) and this run only 62, so the count is inflated; the run itself lists as fixed and green now: wax/test_theory.wax "the axioms a law rests on", wax/test_theory_verify.wax "a proposition implies itself by the function giving its proof".

Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-8bf0a632d47fb2e3, 7.8M). Samples folder present. Setup: 33 s. Run: ~142 min (8502 s).
