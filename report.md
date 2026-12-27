# Cloud landing suite: land-cloud-raise-line-of-use

## Setup warnings
none

- Branch: land-cloud-raise-line-of-use ebe4ae1 "chore: cloud run of raise-line-of-use behind the others"; first parent a24ed01; main 1bf7477
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: check class_page direct_run_proof_steps dynamic errors functions_calls hello raise records rules samples self theory_subtypes theory_verify traits types . Areas run: all of them (every asked area has a result file). Samples ran (test_samples.sh produced results; sound sample skipped, needs SDL3).
- Baseline: 021e2af, 2 hours old: wax tests: 6295 ✓, 309 ✗, 23 ⊘ skipped in 499 tests, 10704 s; failed: test_R_wanted.
- This run: wax tests: 864 ✓, 35 ✗, 4 ⊘ skipped in 27 tests, 2216 s; failed: test_errors_wanted.
- NEWLY FAILING (by test name): none. All 35 red lines are also red in the baseline.
- NEW lines (test file absent from baseline): none seen.
- Newly passing: not determinable per file (result lines carry no file name); the 272 baseline-only red names include tests of areas not run.
- Native wax built: yes (hello green, no build-log errors). Compiler packed: yes (wax1-d0ce3be5e7f23740, 6.8M).
- Setup: 53 s. Run: ~37 min (2216 s).
