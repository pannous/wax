# Cloud landing suite: land-cloud-fiftysecond-all

## Setup warnings
none

- Branch: land-cloud-fiftysecond-all, 5f14f1f7 "test: areas for the cloud"; first parent 1e5cfbcf; main ff2464e2
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: check errors foreign hello law_runs laws library modules optional proof theory theory_elaborate theory_induction theory_logic theory_statements theory_subtypes theory_verify types 
- Areas run: 50 test files ran (52 result files); my per-area check of result files was crude, so no area is confirmed missing, none confirmed complete either
- Baseline: de771e88, 54 minutes old, "6762 ✓, 276 ✗, 22 ⊘ in 504 tests"
- This run: wax tests: 1374 ✓, 130 ✗, 0 ⊘ skipped in 50 tests, 3160 s; failed: test_errors_wanted.wax test_optional_wanted.wax
- NEWLY FAILING (1): ✗ an optional is still known present in a loop that calls no function of the program: got "check_loop_kept.wax line 5:64: no + takes (int?, int); the nearest: +(a: int, b: int) as int ..." (wax/test_check.wax; the run's own "regressions, red and not in test/reds.txt" line names the same test)
- Fixed, green now: wax/test_theory_logic.wax: Exists eliminates into Prop only
- NEW lines (file not in baseline): none seen
- Newly passing: the raw count of 145 is not meaningful, since the baseline covers the whole suite and this run only part of it
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (/tmp/build.tar.xz, 8.0M)
- Setup: 42 s; run: 52 min
