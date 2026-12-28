# Cloud landing suite: land-cloud-verified-build

## Setup warnings
none

- Branch: land-cloud-verified-build, 10cac04 "fix: a verified build keeps every function its kept code names"; first parent 6899916; origin/main 6899916
- Areas: from the commit's cloud-areas line (17 areas, incl. samples). Areas asked = Areas run (all 17 have result files; samples folder present).
- Baseline: 6899916, 5 hours old: wax tests: 6281 ✓, 310 ✗, 23 ⊘ in 500 tests (full suite, so it is a superset of this run)
- This run: wax tests: 906 ✓, 116 ✗, 6 ⊘ skipped in 42 tests, 5755 s
- NEWLY FAILING (by test name, against the baseline): 0
- NEW lines (test files absent from baseline): none found
- NEWLY PASSING: comm reported 192, but that is only baseline reds from test files outside this areas run; it does not mean fixes. The 116 reds here are all in the baseline too (mostly the wax/test_theory* files plus test_certificates, test_language_proof and test_samples).
- Native wax built: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes (wax1-2f18513d081fec8a, 5.8M)
- Setup: 44 s; run: ~96 min
