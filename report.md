# Landing suite: land-cloud-sixtysecond-tip

## Setup warnings
none

- Branch: land-cloud-sixtysecond-tip, c7ab2286 "test: areas for the cloud"; first parent 37d17082; main 7c0b2b66
- Areas asked: certificates direct_run_proof_steps hello json_class law_runs lists modules native samples signals storage (from the cloud-areas line)
- Areas run: all of them (15 test files, with result files)
- Baseline: 1ed4849b, 69 minutes old, full suite: 6855 ✓, 275 ✗ in 508 tests
- This run: wax tests: 758 ✓, 3 ✗, 6 ⊘ skipped in 15 tests, 3431 s (failed: wax/test_modules.wax)

## NEWLY FAILING (both in wax/test_modules.wax; the run lists them as "red and not in test/reds.txt")
- ✗ a compiled module's last statement that gives a value runs once: got "tick\n0", expected "tick\n1"
- ✗ an optional a compiled module's function empties is known to be empty: got "yes", expected "no"

Also red: "a compiled module and the program using it share the values of a file both use: got "0", expected "2"" (already in test/reds.txt, not new).

NEW lines (file not in baseline): none identified
NEWLY PASSING: 2 (a proposition with a witness stands beside a page's markup; an enum's parameter p is its own, not the p of a library)

- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-eb06590ce69bd544, 8.0M)
- Setup: 35 s; run: about 57 minutes
