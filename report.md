INCOMPLETE: enums
# Cloud landing suite: land-cloud-unsettled-shown

## Setup warnings
none

- Branch: land-cloud-unsettled-shown @ 7bc10b2 "chore: cloud run of unsettled-shown on main"; first parent f3c6172; main 5b0b45b
- Areas asked: hello self rules functions_calls functions_returns events signals markup lists_page conversion interpolation units data channels enums samples samples_lost
- Areas run: all but enums (run.sh refuses it: "no test of enums"; no test file by that name exists, only test_enum_page/test_enum_wanted). The first run with enums aborted at once; the second run left it out.
- Baseline: 3f5d682 (2 hours old, "chore: update from wap 2faf324f"): 5397 ✓, 639 ✗, 10 ⊘ in 472 tests
- This run: wax tests: 542 ✓, 20 ✗, 1 ⊘ skipped in 25 tests, 3731 s (about 62 min). Failed: test_channels_wanted, test_conversion_wanted, test_data_wanted, test_markup_wanted, wax/test_samples.sh
- NEWLY FAILING against baseline (by name): none among the _wanted files; all 18 red lines there are in the baseline.
- NEW (the baseline holds no test_samples result): 2 lines in wax/test_samples.sh
  - ✗ every headless sample compiles: got samples/crates/regex_and_sha2.wax line 1:1: no module crate: neither crate.wax nor crate.warp beside the program or in .../wax-seed/lib ...
  - ✗ every sample with a kept text prints it: got acceleration/gpu_f16.wax: < ...
  Samples folder was present.
- NEWLY PASSING: 0
- Native wax built: hello green (12 ✓), no build error seen
- Compiler packed: yes (wax1-36d7b4ab4e86f50d, 4.5M)
- Setup: 14 s
- Some tests were killed by scripts/guarded.sh (timeouts), which made the run long.
