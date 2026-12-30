# Landing suite: land-cloud-deploy-window-a

## Setup warnings
none

- Branch: land-cloud-deploy-window-a, 1f8da9d3, "chore: cloud run of deploy-window on main"; first parent c36b3e6d; main 08340864
- Areas: cloud-areas line present: lambda_page lambda_wanted library cli
- Areas asked: cli lambda_page lambda_wanted library
- Areas run: cli, lambda_page, lambda_wanted, library (7 tests; test_hello.sh's result file is left from the hello check)
- Baseline: 3813c600, 6 hours old (full suite, 6663 ✓, 275 ✗); compared only the files that ran, none of which are red there
- This run: wax tests: 260 ✓, 0 ✗, 0 ⊘ skipped in 7 tests, 1759 s
- NEWLY FAILING: none. NEW lines: none. NEWLY PASSING: 0
- One test process was killed by scripts/guarded.sh (line 307 "Killed") but the run still ended with 0 ✗.
- Native wax built: hello green (13 ✓), no build error seen. Compiler packed: yes (wax1-ff296dacaca5730b, 7.7M).
- Setup: ~37 s (toolchain); run: ~29 min
