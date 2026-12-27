# Landing suite: land-cloud-members-after-dot

NOT RUN: test_samples.sh (ran, but left no result file with a ✓ or ✗ line in data/wax-tests; samples folder present)

## Setup warnings
none

- Branch: land-cloud-members-after-dot c1739c5 "chore: whole suite of members-after-dot"; first parent bc70a68; main 145ae3f
- Areas: whole suite (no cloud-areas line). Areas asked: (none). Areas run: all.
- Baseline: 505f0d9 (15 seconds ago at fetch, hourly full suite): wax tests: 6220 ✓, 320 ✗, 22 ⊘ skipped in 497 tests, 7187 s
- This run: wax tests: 6225 ✓, 320 ✗, 22 ⊘ skipped in 498 tests, 9706 s; failed: test_R_wanted.w ... (9706 s)
- NEWLY FAILING: none (318 distinct red names in both, identical sets)
- NEW lines: none
- NEWLY PASSING: 0
- Native wax built: yes (hello green, no build errors)
- Compiler packed: yes (wax1-a9695f5f07121ea7, 5.6M)
- Setup: 46 s; run: ~162 min
