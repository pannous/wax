# Cloud landing suite: land-cloud-loop-own-words

## Setup warnings
none

- Branch: land-cloud-loop-own-words, 9311516, "chore: cloud run of loop-own-words"; first parent 1a4e5d5; origin/main 1bf7477
- Areas: from the commit (cloud-areas line): modules loops for_page functions_calls rules overloading operators lists numbers samples self hello native library
- Areas asked: for_page functions_calls hello library lists loops modules native numbers operators overloading rules samples self
- Areas run: all but native. run.sh printed "test_native.sh not run: nothing under wax/extensions/native wax/core/emit wax/core/format.wax test/wax/test_native.sh changed since origin/main".
- INCOMPLETE: native (skipped by run.sh as unchanged). NOT RUN: test_native.sh.
- Baseline: f0bfd9b, 89 seconds old, "chore: wax full suite 6331 ✓, 303 ✗ in 500 tests ..."
- Summary: wax tests: 938 ✓, 7 ✗, 4 ⊘ skipped in 22 tests, 2068 s
- Baseline summary: wax tests: 6331 ✓, 303 ✗, 23 ⊘ skipped in 500 tests, 10818 s (whole suite)
- NEWLY FAILING: none. All 7 red lines are also red in the baseline, by test name.
- NEW lines: 0
- Newly passing: not counted per file (the count against the whole baseline is not meaningful for an areas run)
- Red lines (all old):
  - a compiled module and the program using it share the values of a file both use: got "0", expected "2"
  - format brackets the reading taken inside a call's brackets once
  - a parameter of kind type takes a type, as one of Type does
  - a type named after a universe is that universe
  - a program's own refl() / True := 0 / case none replacing the language's word is refused (3 lines)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-3bc257e7d9b74e4d, 5.8M)
- Setup: 61 s; run: about 34 minutes
