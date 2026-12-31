# Cloud landing suite: land-cloud-unsettled-list-said

## Setup warnings
none

- Branch: land-cloud-unsettled-list-said, fa5cb4b3, "chore: cloud run of unsettled-list-said on main"; first parent d896232a; main 76d0bc9a
- Areas: from the commit (`cloud-areas:`): errors storage rules functions_calls samples
- Areas asked: errors functions_calls rules samples storage; Areas run: the same (8 test files, all with results)
- Baseline: e02caede, 4 minutes old, "wax full suite 6762 ✓, 276 ✗ in 504 tests ..."
- This run: wax tests: 275 ✓, 1 ✗, 3 ⊘ skipped in 8 tests, 1790 s; failed: test_errors_wanted.wax
- Baseline summary: 6762 ✓, 276 ✗, 22 ⊘ in 504 tests (full suite)
- NEWLY FAILING: none. The one red ("effects of a function that can fail name Fail, try removes it", test_errors_wanted.wax: "effects of divided: ... write their types, `divided(x: int)`") is also red in the baseline.
- NEW lines: none. NEWLY PASSING: 0 among the test files that ran.
- Samples folder present; test_samples.sh 4 ✓ (3 samples skipped: no libwgpu_native / SDL3).
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-eaf6a6b5771a14a1, 8.0 MB).
- Setup: 51 s; run: ~30 min.
