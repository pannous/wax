# Cloud landing suite: land-cloud-simplify-native

## Setup warnings
none

- Branch: land-cloud-simplify-native, 84afa75, "refactor: the native driver and the package fetcher say each thing once"
- First parent: not resolved (shallow clone, `git fetch --deepen=1` failed: "Needed a single revision"). main: 07bd109
- Areas (from the commit's cloud-areas line): native cli cli_wanted packages raise sandbox usage format_wanted laws_page law_runs
- Areas asked: cli cli_wanted format_wanted law_runs laws_page native packages raise sandbox usage
- Areas run: all of them (hello also ran)
- Baseline: main test/results.txt at 021e2af, 25 minutes old: 6295 ✓, 309 ✗, 23 skipped in 499 tests (full suite)
- This run: wax tests: 392 ✓, 1 ✗, 3 ⊘ skipped in 11 tests, 1263 s; failed: wax/test_cli_wanted.wax
- NEWLY FAILING: none. The one red, "an error in the debug build mode names its file and line: got no, expected yes", is also red in the baseline.
- NEW lines (test files not in the baseline): none
- NEWLY PASSING: 0 in the compared files
- Native wax built: yes (hello green, no build errors)
- Compiler packed: yes (wax1-726b06cf2f56540b, 5.8M)
- Setup: 37 s; run: ~21 minutes
