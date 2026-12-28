# Cloud landing suite: land-cloud-simplify-native-3

## Setup warnings
none

- Branch: land-cloud-simplify-native-3 @ 864b285 "fix: a module of any source ending is searched for the packages it uses"
- First parent: cce4eb3; origin/main: 130a468
- Areas (from commit cloud-areas line): cli cli_wanted format_wanted law_runs laws_page native packages raise sandbox usage 
- Areas asked: all of the above; Areas run: same (11 test files incl. laws_page and law_runs). No missing areas.
- Baseline: 6899916, 12 hours ago (full-suite run; 6281 ✓, 310 ✗)
- Summary: wax tests: 395 ✓, 1 ✗, 3 ⊘ skipped in 11 tests, 1312 s; failed: wax/test_cli_wanted.wax 
- Newly failing: none. The one red, "an error in the debug build mode names its file and line: got no, expected yes" (test_cli_wanted), is red in the baseline too.
- NEW lines: none. Newly passing: none seen (only the 11 files that ran compared).
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-2d3accd5d73fba0a, 5.8M).
- Setup: 36 s. Run: about 22 min (1312 s).
