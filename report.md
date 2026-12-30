# Cloud landing suite: land-cloud-terminal-input-asked

## Setup warnings
none

- Branch: land-cloud-terminal-input-asked, 89cdfbbe, "test: functions at a terminal"; first parent b9c6f7e8; main b51367d3
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: certificates cli files hello native playground self terminal
- Areas run: certificates cli files hello native playground self terminal (all have result files)
- Baseline: 59eb03c5 (21 minutes old, full suite): 6737 ✓, 273 ✗, 23 ⊘ in 504 tests
- This run: wax tests: 303 ✓, 0 ✗, 5 ⊘ skipped in 10 tests, 4249 s
- Newly failing: none (no ✗ lines at all)
- NEW lines: none
- Newly passing: 0 versus baseline reds in these files (none listed); run.txt notes "fixed, green now": wax/test_playground.sh: the page loads
- NOT RUN: none
- Native wax built: yes (tree's wax1 built from seed; hello green)
- Compiler packed: yes (wax1-a488e9210d2971e2, 8.0M)
- Setup: 51 s; run: ~71 minutes (several tests were killed by the guard caps once, run.txt shows "Killed" lines, yet all ended green; job-slot waited 602 s on a slot)
