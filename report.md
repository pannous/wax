# Landing suite: land-cloud-unused-pure-value-count2

## Setup warnings
none

- Branch: land-cloud-unused-pure-value-count2, 37816df "test: count the hints of unused values"; first parent 73105ba; main ee3091e
- Areas: from commit `cloud-areas:` line (not the whole suite)
- Areas asked: hintcensus0 hintcensus1 hintcensus2 hintcensus3 hintcensus4 hintcensus5
- Areas run: hintcensus0..5 (all six)
- Baseline: ee3091e, 61 minutes old, "wax tests: 6444 ✓, 289 ✗ ..." — it holds no hintcensus file, so every red line here is NEW.
- This run: `wax tests: 0 ✓, 99 ✗, 0 ⊘ skipped in 6 tests, 1728 s`
- Newly failing: none comparable (no baseline for these files). NEW red lines by file: hintcensus0 9, hintcensus1 13, hintcensus2 21, hintcensus3 28, hintcensus4 17, hintcensus5 11 (99 total; each is a HINTFAIL or HINTDONE line, e.g. "HINTFAIL test/test_optional_wanted.wax: this gives ø, the function says it gives int").
- Newly passing: 0
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes, wax1-05c499c2fe52ecf9, 7.3M
- Setup: 31 s; run: about 29 minutes
- Note: the push that fired this routine was land-cloud-tail-loops-gcc, but main's rules pick the newest unclaimed branch, which was this one.
