# Landing suite: land-cloud-facts-carried-once-2

## Setup warnings
none

- Branch: land-cloud-facts-carried-once-2, db70f3d "perf: the facts a rebuilt node takes from its original are added at once, not by a new node for each"
- First parent: 6b051aa; origin/main: 6b051aa
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: class effects enum functions hello map_helpers maps theory
- Areas run: the same eight (46 test files, all with results)
- Baseline: c3c3cc1, 75 minutes old (full suite at 19d68bc): 6568 ✓, 287 ✗ in 502 tests
- This run: wax tests: 1139 ✓, 139 ✗, 0 ⊘ skipped in 46 tests, 1987 s
- NEWLY FAILING (by test name, vs baseline): 0
- NEW lines (test files absent from baseline): none found
- NEWLY PASSING: 4 (approximate, by name): a function that gives nothing is no map's, at the user's line; a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other
- The 139 reds are the baseline's own (failed files: class_wanted, effects_wanted, functions_wanted, many theory*); the run lists test_theory and test_theory_verify "fixed, green now".
- Native wax built: yes (hello green, 13 ✓ in 8 s). Compiler packed: yes (wax1-f2d75ae2e72fca52, 7.8M)
- Setup: 30 s. Run: about 33 minutes.
