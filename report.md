# Cloud landing suite: land-cloud-data-lists

## Setup warnings
none

- Branch: land-cloud-data-lists, 12709769, "refactor: data written as a list, a list of texts or a named entry is made by one word each"
- First parent: 0e0eba41; main: 0e0eba41
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: hello data events units pattern_matching modules reflection rules library packages certificates answers proof_page theory_proof_steps native samples
- Areas run: all of them except native (test_native.sh not run: nothing it sees changed since origin/main); samples ran
- Baseline: 82260a30, 4 hours old (main's test/results.txt)
- This run: wax tests: 720 ✓, 4 ✗, 3 ⊘ skipped in 25 tests, 4008 s
- Baseline: wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 9801 s (whole suite)
- NEWLY FAILING: none (the 4 reds are all in the baseline: pattern_matching_wanted, reflection_wanted, modules)
- NEW lines: none
- Newly passing: the comparison counted 275 baseline-only red lines, which are mostly tests not run in this areas run, so it is not a count of fixes
- Native wax built: yes (hello green)
- Compiler packed: yes (wax1-ea385a93a5c1585b, 7.9M)
- Setup: 31 s; run: about 67 min
