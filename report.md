# Landing suite: land-cloud-stack-tip-1231k

## Setup warnings
none

- Branch: land-cloud-stack-tip-1231k, adba4d20, "refactor: a lettered read is built in one place, whichever side gives the letter's type"
- First parent: 23c7fb0e; origin/main: 84d9460e
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all.
- Baseline: d9f45f19 (2 hours old) `wax tests: 6822 ✓, 272 ✗, 23 ⊘ skipped in 505 tests, 9736 s`
- This run: `wax tests: 6861 ✓, 275 ✗, 23 ⊘ skipped in 508 tests, 10041 s`
- NEWLY FAILING (3), all with the same cause, in wax/test_direct_run_proof_steps.wax and wax/test_effects.wax:
  - ✗ a proposition with a witness stands beside a page's markup: got ".../bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f..."
  - ✗ an enum whose case holds a proof of not p compiles: got ".../system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f..."
  - ✗ an enum's parameter p is its own, not the p of a library: got ".../system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f..."
- NEW lines (test file absent from baseline): not computed beyond the 3 new test files (508 vs 505 tests); the 3 newly failing lines above are the only new reds by name.
- Newly passing: 0
- Native wax built: yes (hello green, 13 ✓ in 6 s)
- Compiler packed: yes (wax1-a0d3085e1c8bf4cc, 8.0M)
- Setup: 41 s; run: about 167 minutes (wall clock; the run's own count is 10041 s)
- Samples: the samples folder was present (43 entries). The toolchain log shows one sample archive fetch (samples/graphics/ez_trees).
- Network: the run's tests tried hosts the sandbox blocks (usgs, wikimedia, polymarket: HTTP 403).
