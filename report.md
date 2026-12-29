# Cloud landing suite: land-cloud-function-lists

## Setup warnings
none

- Branch: land-cloud-function-lists, 6b0cceb4, "test: functions in a list"; first parent 45412835; main 4fad6394
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: as_page binding closure_page direct_run_proof_steps dynamic functions functions_calls hello lists operators reader reflection_page rules samples theory 
- Areas run: all asked; every asked area has a result file. NOT RUN: none.
- Baseline: 7c8ef601 (8 minutes old at check), full suite: 6620 ✓, 281 ✗, 23 ⊘ in 502 tests
- This run: wax tests: 1489 ✓, 120 ✗, 3 ⊘ skipped in 53 tests, 2333 s
- NEWLY FAILING: none
- NEW (file absent in baseline): none
- NEWLY PASSING: 3 (a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other)
- Native wax built: yes (hello green, 13 ✓ in 7 s). Compiler packed: yes (build.tar.xz, 7.8M)
- Setup: 57 s; run: about 39 minutes
- Note: a stray second run.sh start briefly overwrote /tmp/run.txt (lock message); the summary line above is from data/wax-tests/summary.txt of the finished run.
