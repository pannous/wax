INCOMPLETE: native
# Landing suite: land-cloud-fiftyfifth-next

## Setup warnings
none

- Branch: land-cloud-fiftyfifth-next, baa1a79f, "test: areas for the cloud"; first parent 6dfc1fde; main dd002240
- Areas asked: check generic_fields hello letters library modules native operators samples theory 
- Areas run: areas run (not the whole suite); 41 test files, all asked areas except native
- NOT RUN: test_native.sh (run.sh: nothing under the native paths changed since origin/main, so it skipped it)
- Baseline: d9f45f19, 18 minutes old at the check (full suite 6822 ✓, 272 ✗, 23 ⊘ in 505 tests)
- This run: wax tests: 1205 ✓, 112 ✗, 3 ⊘ skipped in 41 tests, 3974 s
- NEWLY FAILING (by test name): 0
- NEW lines (test files the baseline lacks): none seen
- NEWLY PASSING among tests that ran: 2 (a universe never holds itself; levels do not include each other)
- One test was killed by guarded.sh (test/wax/run.sh line 310) and its test is red.
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-b318e69210fa06f2, 8.0M)
- Setup: 291 s (toolchain plus hello); run: ~66 min
- All 112 red lines are also red in the baseline (same test names).
- test_theory_logic.wax: "Exists eliminates into Prop only" is reported as fixed-and-green by run.sh (--known).
