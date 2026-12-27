INCOMPLETE: native (run.sh skipped test_native.sh: nothing under wax/extensions/native, wax/core/emit, wax/core/format.wax changed since origin/main)

# Landing suite: land-cloud-shared-file-refused

## Setup warnings
none

- Branch: land-cloud-shared-file-refused 26a22b9 "chore: cloud run of shared-file-refused on main"; first parent 627bf99; origin/main 1bf7477
- Areas: from the commit's cloud-areas line
- Areas asked: build_contracts build_identity events library modules modules_wanted native samples use_page use_wanted wasm_wanted words_without_use 
- Areas run: events, library, modules, modules_wanted, use_page, use_wanted, words_without_use, build_contracts, build_identity, samples, wasm_wanted (plus library_names_wanted)
- NOT RUN: native
- Baseline: 021e2af (84 minutes old), full suite: 6295 ✓, 309 ✗, 23 skipped in 499 tests
- This run: wax tests: 382 ✓, 3 ✗, 6 skipped in 12 tests, 2487 s
- NEWLY FAILING: none. The 3 reds are all in the baseline:
  - versions compare part by part (got line 4:66: nothing defines 0, neither as a function nor as a field of exact ...)
  - a missing part of a version is 0 (same error)
  - a compiled module and the program using it share the values of a file both use (got "uses_bumping.wax and bumping.wasm would each have their own TALLY (tally.wax): use the source of bumping.wasm ...", expected "2")
- NEW lines (test files absent from the baseline): none
- NEWLY PASSING: not determinable per file (the baseline has no file sections); none of the 3 reds turned green
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes, wax1-cc990e9809ecb82a, 5.8M
- Setup: 36 s; run: about 41 minutes
