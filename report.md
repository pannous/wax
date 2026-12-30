# Cloud landing run: land-cloud-main-library

## Setup warnings
none

- Branch: land-cloud-main-library, 932450a, "test: does main verify the markup laws in the cloud"
- First parent: b51367d; main: b51367d
- Areas: asked (cloud-areas: library); Areas asked: library; Areas run: library (test_library_names_wanted.wax, wax/test_library.sh)
- Baseline: 59eb03c (13 min old), full suite: 6737 ✓, 273 ✗, 23 ⊘ in 504 tests
- This run: wax tests: 205 ✓, 1 ✗, 0 ⊘ skipped in 2 tests, 1469 s
- NEWLY FAILING (1):
  ✗ lib/markup.laws.wax verifies: got verifier exited 1: certificates: 1886 hit, 1000 unasked, 0 kernel changed, 0 axiom gone, 4 type changed, 0 value changed, 0 other question
  (the baseline holds no red line for it; the run listed it as a regression not in test/reds.txt)
- NEW lines: none. Newly passing: 0.
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (build.tar.xz, 7.9M).
- Setup: ~39 s; run: ~25 min.
