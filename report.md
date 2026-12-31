# Cloud landing suite: land-cloud-unpacked-at-once

## Setup warnings
none

Branch: land-cloud-unpacked-at-once, f77d3c8 "chore: cloud run of the touched areas"; first parent abee1a3; main 9917167.
Areas: from the commit's cloud-areas line (not the whole suite).
Areas asked: functions_calls library module_types modules packages packed rules shared_library standard_library
Areas run: the same nine (test files all have results; none NOT RUN, none INCOMPLETE).
Baseline: main's test/results.txt at 9917167, 69 minutes old ("chore: wax full suite"); its summary: wax tests: 6761 ✓, 274 ✗, 23 ⊘ skipped in 504 tests, 13473 s.
This run: wax tests: 542 ✓, 1 ✗, 0 ⊘ skipped in 12 tests, 1920 s; failed: wax/test_modules.wax

NEWLY FAILING: none.
The one red ("a compiled module and the program using it share the values of a file both use: got "0", expected "2"") is red in the baseline too.
NEW lines (test files absent from the baseline): none.
NEWLY PASSING: 0 (of this run's test files).
Two tests were killed by the guard (its time caps) and run.sh went on; their results are as counted above.

Native wax built: yes (hello green, 13 ✓).
Compiler packed: yes (wax1-6ecfde7d43502919, 8.0M).
Setup: 37 s. Run: about 32 minutes (1920 s).
