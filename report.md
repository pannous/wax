# Cloud landing suite: land-cloud-geometry-laws

## Setup warnings
none

- Branch: land-cloud-geometry-laws, 935ba80, "test: geometry-laws in the cloud"; first parent 00bd62a; origin/main 4bca12b
- Areas: from the commit (`cloud-areas:`): certificates law_runs laws_page geometry. Areas asked = areas run (hello also ran).
- Baseline: c3c3cc1 (17 min old) full suite 6568 ✓, 287 ✗ in 502 tests
- This run: wax tests: 89 ✓, 2 ✗, 0 ⊘ skipped in 4 tests, 3854 s
- NEWLY FAILING (by test name vs baseline; the baseline holds no red line for these areas):
  - ✗ test_certificates.sh exited 137
  - ✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: .../bin/wax .../wax-seed/verify.wasm --seed .../wax-seed --certificates --certify /home/...
  (run.txt: "regressions, red and not in test/reds.txt")
- test_geometry, test_laws_page, test_law_runs: all green.
- NEW lines: none. NEWLY PASSING: 0.
- Native wax built: yes (hello green, 13 ✓ in 17 s). Compiler packed: yes (/tmp/build.tar.xz, 7.8M).
- Setup 67 s (toolchain); run 64 min (3854 s). Machine was slow: job-slot waited 600 s on slots held by check.wasm/verify jobs.
- NOT RUN: none.
