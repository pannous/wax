# Cloud landing suite: land-cloud-leap-law

## Setup warnings
none

- Branch: land-cloud-leap-law, 86f2d6e "cloud test of leap-law"; first parent 76d0bc9; main e02caed
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: laws_page library library_page
- Areas run: laws_page library library_page (test_laws_page.wax, test_library.sh, test_library_page.sh; also test_library_names_wanted.wax and test_hello.sh ran)
- Baseline: e02caed, 49 minutes old: `wax tests: 6762 ✓, 276 ✗, 22 ⊘ skipped in 504 tests`
- This run: `wax tests: 215 ✓, 0 ✗, 0 ⊘ skipped in 4 tests, 1833 s`
- NEWLY FAILING: none
- NEW lines (files the baseline lacks): none
- NEWLY PASSING: the baseline's summary lists wax/test_library.sh among its failed tests (no ✗ lines of it in its results.txt); it is green here. One test was killed by the guard during the run, but the run reports 0 ✗.
- Native wax built: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes (wax1-ca2ef5b7817befc3, 8.0M)
- Setup: 39 s; run: about 31 minutes (1833 s)
