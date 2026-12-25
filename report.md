# Cloud landing suite: land-cloud-forced-conversion-2

## Setup warnings
none

- Branch: land-cloud-forced-conversion-2 @ d563447 "feature(minor): x as! T forces a value by the lossy rule its type declares"
- First parent: 0d12f1d; main: 0d12f1d
- Areas asked: (none) — whole suite. Areas run: whole suite (485 tests). Samples folder present (43 entries).
- Baseline: ccfcb54 (3 hours ago) chore: wax full suite
- This run:  wax tests: 5921 ✓, 360 ✗, 21 ⊘ skipped in 485 tests, 5
- Baseline:  wax tests: 5827 ✓, 365 ✗, 21 ⊘ skipped in 485 tests, 6
- NEWLY FAILING: none
- NEW lines (files absent from baseline): 0
- NEWLY PASSING: 5
  - ✗ as! forces a value by the wanted type's lossy rule: an int wraps into a byte
  - ✗ as! wraps 2^63 into an i64
  - ✗ as! wraps an int into an i32: 2^31
  - ✗ as! wraps an int into an i32: 2^40
  - ✗ test_pattern_matching_page.wax compiled and ran
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-b966f3192051cfd0, 5.0M)
- Setup: 29 s; run: ~94 min (5629 s)
