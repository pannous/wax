# Cloud landing suite: land-cloud-math-laws
## Setup warnings
none

- Branch: land-cloud-math-laws 72fcbbb "test: the areas of math's laws"; first parent 5478c63; main 00c6397
- Areas: from the commit's cloud-areas line (not whole suite)
- Areas asked: certificates law_runs laws_page math
- Areas run: certificates law_runs laws_page math (all four have result files)
- Baseline: 7293cbc, 3 hours old (whole suite: 6429 ✓, 288 ✗ in 501 tests)
- This run: wax tests: 100 ✓, 2 ✗, 0 skipped in 4 tests, 3788 s; failed: wax/test_certificates.sh

## NEWLY FAILING
- ✗ test_certificates.sh exited 137
- ✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: wax-seed/verify.wasm --certificates --certify ...
  (all 16-20 certificate checks printed ✓ before the stall; the script hung in a `wax verify --certificates --certify` call; the job-slot waited 600 s on slots held by verify/check.wasm)

NEW lines: 0. Newly passing: n/a (baseline is a whole-suite run; only the four areas' files compared, none newly passing).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-8a540fded74158f0, 7.2M). Setup: 61 s. Run: ~63 min.
