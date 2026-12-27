# Cloud landing suite: land-cloud-library-helpers-visible

## Setup warnings
none

- Branch: land-cloud-library-helpers-visible, 1d95ed2, "chore: cloud run of library-helpers-visible"; first parent 1ae6a6f; main f386dc2
- Areas: cloud-areas line present. Areas asked: reflection reflection_dir reflection_page reflection_wanted samples. Areas run: the same five (test_reflection, test_reflection_dir, test_reflection_page, test_reflection_wanted, test_samples.sh); nothing missing.
- Baseline: 28cd9d7 (2 hours ago), full suite 6249 ✓, 311 ✗ in 497 tests
- This run: wax tests: 53 ✓, 1 ✗, 3 ⊘ skipped in 5 tests, 2136 s; failed: test_reflection_wanted.wax
- NEWLY FAILING: none. The one red line (`f.name: got line 26:18: nothing defines name…`) is also red in the baseline.
- NEW lines (test file not in baseline): none
- NEWLY PASSING: 0
- NOT RUN: none (samples ran, 1852 s)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-584f3d16..., 5.7M)
- Setup: 37 s toolchain, hello ~6 min; run ~36 min
