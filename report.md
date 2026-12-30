# Cloud landing suite: land-cloud-words-placed-once

## Setup warnings
none

- Branch: land-cloud-words-placed-once, 1113881e, "chore: cloud run of the touched areas"; first parent d803514b; main 9917167b
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: functions_calls library module_types modules packages packed rules shared_library standard_library
- Areas run: the same 9 (12 test files; result files for all present)
- Baseline: 9917167b (41 min old) full suite: 6761 ✓, 274 ✗
- This run: wax tests: 542 ✓, 1 ✗, 0 skipped in 12 tests, 1797 s
- NEWLY FAILING: none. The one red ("a compiled module and the program using it share the values of a file both use: got "0", expected "2"", wax/test_modules.wax) is red in the baseline too.
- NEW lines: none. Newly passing: none among the files run (the 271 baseline-only reds belong to files not asked for).
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-c3b28faa935d0d47, 8.0M)
- Setup: 40 s. Run: about 30 min.
