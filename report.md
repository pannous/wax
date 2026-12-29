# Landing suite: land-cloud-tail-loops-gcc

## Setup warnings
none

- Branch: land-cloud-tail-loops-gcc, a42aee9, "test: trial, never to land: native programs on Linux with gcc and the wasm2c of ac0f6429"
- First parent: bad3e8e; origin/main: bad3e8e
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: native
- Areas run: native (wax/test_native.sh)
- Baseline: ee3091e, 22 minutes old at the time of the run. Baseline summary: 6444 ✓, 289 ✗, 23 ⊘ in 501 tests (full suite). The baseline holds no result lines for test_native.sh.
- This run: wax tests: 177 ✓, 3 ✗, 3 ⊘ skipped in 1 tests, 1930 s
- Native wax built: yes (hello green, 13 ✓ in 12 s)
- Compiler packed: yes (build.tar.xz, 7.2M)
- Setup: 59 s. Run: about 32 min.

## NEWLY FAILING
✗ trial: the wasm2c is the one with the rule and the C compiler is gcc: got 4
✗ a wasm2c of another checksum is refused: got 0
✗ a release's wasm2c goes beside its native wax: got curl: (22) The requested URL returned error: 404

These three lines are also NEW: the baseline holds no ✗ line for test_native.sh. All 3 are in the wasm2c/gcc trial tests (the commit's own subject). The release download answers HTTP 404.

## NEWLY PASSING
0 (the baseline holds no test_native.sh lines to compare)
