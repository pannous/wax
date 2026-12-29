# Cloud landing suite: land-cloud-regex-laws

## Setup warnings
none

- Branch: land-cloud-regex-laws, 552418e7, "test: regex-laws in the cloud"
- First parent: 3fd9a7da; main: 7538b473
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: certificates law_runs laws_page regex regex_infix
- Areas run: certificates law_runs laws_page regex regex_infix (all five have result files; NOT RUN: none)
- Baseline: d6b0483b, 30 minutes old (full suite, 6591 ✓, 281 ✗ in 502 tests); only the test files that ran were compared
- This run: `wax tests: 106 ✓, 0 ✗, 0 ⊘ skipped in 5 tests, 3171 s`
- Newly failing: none (0 ✗ lines)
- NEW lines: none
- Newly passing: 0 (the baseline's reds for these files: none relevant)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-3e2db4e13aff8e16, 7.8M)
- Setup: 66 s; run: about 53 minutes (3171 s). The job-slot wait for verify/check held the slots for long stretches.
