# Cloud landing suite: land-cloud-verify-programs-2

## Setup warnings
none

- Branch: land-cloud-verify-programs-2, 6dce1b3, "test: a share of the programs with proofs is verified, never to land"
- First parent: 1b9e34f; main: ee3091e
- Areas asked: verify_part_3 verify_part_4 (cloud-areas line); areas run: verify_part_3 verify_part_4. Nothing missing.
- Baseline: ee3091e, 3 hours old, "wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11403 s"
- This run: `wax tests: 56 ✓, 4 ✗, 0 ⊘ skipped in 2 tests, 2213 s`
- Native wax: built (hello green, 13 ✓). Compiler packed: yes (wax1-8bd49adf9558210c, 7.2M).
- Setup: 38 s. Run: ~37 min (job-slot waited 600 s on slots held by verify.wasm runs).

## Newly failing
The baseline holds no result lines for test_verify_part_3/4, so all four reds are NEW (wax/test_verify_part_3.sh: 2, wax/test_verify_part_4.sh: 2). Neither is listed in test/reds.txt (the run flagged them as regressions):
- ✗ verifies samples/graphics/julia_sliders.wax: got 1 .../lib/host/native/gpu.wax line 569:9: this calls member_laid_out (line 589 of gpu.wax), which wax refuses: why = member_laid_out(layout, name, values[name])
- ✗ verifies samples/errors/errors.wax: got 1 , expected 0
- ✗ verifies samples/graphics/fluid_25d.wax: got 1 , expected 0
- ✗ verifies samples/graphics/fluid_flame_mouse.wax: got 1 , expected 0

## Newly passing
Not meaningful for an areas run (the other 287 baseline reds are in test files that did not run).
