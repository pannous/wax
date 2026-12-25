# Landing suite report: land-cloud-forced-class-2

## Setup warnings
none

- Branch: land-cloud-forced-class-2, b46a974 "feature(minor): a map forced into a class drops the fields it does not know"
- First parent: d563447; origin/main: 0d12f1d
- Areas: whole suite (no cloud-areas line). Areas asked: (none). Areas run: all.
- Baseline: ccfcb54, 3 hours old, "5827 ✓, 365 ✗ in 485 tests"
- This run: wax tests: 5924 ✓, 360 ✗, 21 skipped in 485 tests, 6600 s
- NEWLY FAILING: none (0)
- NEW lines (test files absent from baseline): none
- NEWLY PASSING: 5
  - as! forces a value by the wanted type's lossy rule: an int wraps into a byte
  - as! wraps 2^63 into an i64
  - as! wraps an int into an i32: 2^31
  - as! wraps an int into an i32: 2^40
  - test_pattern_matching_page.wax compiled and ran
- Samples ran (test_samples.sh result present).
- Native wax: no build errors noted; hello green (13 ✓ in 7 s).
- Compiler packed: yes (wax1-47cce27781103d32, 5.0M)
- Setup: 31 s; run: ~110 min (6600 s)
- Note: the branch that fired the trigger (land-cloud-forced-conversion-2) was not tested; the newest unclaimed branch was land-cloud-forced-class-2, per the instructions.
