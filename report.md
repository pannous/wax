# Cloud landing suite: land-cloud-twentyninth-lists

## Setup warnings
none

- Branch: land-cloud-twentyninth-lists, f52951ac, "test: data-lists and fetch-typed on the full stack"; first parent 2c162e8f; origin/main 3cdef11d
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: answers data events hello law_runs library modules packages pattern_matching process proof_page reflection rules samples theory_proof_steps units
- Areas run: all of them (every asked area has a result file)
- Baseline: 3813c600, 29 minutes old: wax tests: 6663 ✓, 275 ✗, 23 ⊘ in 503 tests
- This run: wax tests: 767 ✓, 4 ✗, 3 ⊘ skipped in 26 tests, 2755 s
- NEWLY FAILING: none. All 4 red lines are also red in the baseline:
  - ✗ [[1, 2], [3, [1, 5]]] find [1, x]: got line 42:75: nothing defines x, neither the program nor the library … expected it compiles
  - ✗ a compiled module and the program using it share the values of a file both use: got "0", expected "2"
  - ✗ f.name: got line 26:18: nothing defines name, neither as a function nor as a field of function … expected it compiles
  - ✗ match [4, 5, 6] { [a, ...rest] => value.length }: got line 23:98: no length takes (function); the nearest:, expected it compiles
- NEW lines (test files the baseline lacks): none among the red lines
- Newly passing: not counted. The baseline's results file has no per-file markers, so the lines of test files that did not run could not be told apart.
- Native wax built: yes (hello green). Compiler packed: yes (wax1-c6e79669703a9a3f, 7.9M)
- Setup 46 s; run about 46 minutes
