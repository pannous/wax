# Cloud landing suite: land-cloud-module-named-in-clash

## Setup warnings
none

- Branch: land-cloud-module-named-in-clash, 3dba35e "chore: cloud run of module-named-in-clash on main"; first parent df1b958; main bad3e8e
- Areas: from a `cloud-areas:` line (not the whole suite). Areas asked: class_page module_types modules samples semver units use_page version. Areas run: the same eight (10 test files; no NOT RUN, no INCOMPLETE).
- Baseline: bad3e8e, 2 hours old (full suite 6438 ✓, 288 ✗ in 501 tests)
- This run: 215 ✓, 1 ✗, 3 ⊘ skipped in 10 tests, 2033 s
- NEWLY FAILING: none. The one red line, `a compiled module and the program using it share the values of a file both use: got "0", expected "2"` (wax/test_modules.wax), is also red in the baseline.
- NEW lines: 0. NEWLY PASSING: 0.
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-53f7c747612c624a, 7.2M).
- Samples were present and test_samples.sh passed.
- Setup: 341 s. Run: about 34 min.
