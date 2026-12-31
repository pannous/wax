# Landing suite: land-cloud-stack-tip-1231i

## Setup warnings
none

- Branch: land-cloud-stack-tip-1231i, 84d9460e, "fix: the resultant of a polynomial with the root 0 no longer divides by zero (card resultant-root-zero)"
- First parent 1aa9c27d; origin/main 33b82a72
- Areas asked: whole suite (no cloud-areas line). Areas run: whole suite. Samples present.
- Baseline: d9f45f19 (2 hours ago): 6822 ✓, 272 ✗, 23 ⊘ in 505 tests
- This run: wax tests: 6855 ✓, 275 ✗, 23 ⊘ skipped in 508 tests, 12409 s
- NEWLY FAILING (3), all in test/wax/test_direct_run_proof_steps.wax (all with a "a proof has no value when the program runs: nothing shows or compares it" error in the seed's types.wasm/system.wax line 235:35; the baseline holds no such line):
  - ✗ a proposition with a witness stands beside a page's markup: got "/home/user/wax/data/wax-tests/wax1-92ff87e7dce9e6fc/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-92ff87e7dce9e6fc/bi
  - ✗ an enum whose case holds a proof of not p compiles: got "/home/user/wax/data/wax-tests/wax1-92ff87e7dce9e6fc/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-92ff87e7dce9e6fc/bin/wax-se
  - ✗ an enum's parameter p is its own, not the p of a library: got "/home/user/wax/data/wax-tests/wax1-92ff87e7dce9e6fc/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-92ff87e7dce9e6fc/bin/
- NEW lines (test file absent from baseline): 3 in test_direct_run_proof_steps (the three above)
- Newly passing: 0
- Native wax built: yes (hello green). Compiler packed: yes (8.0M)
- Setup: 52 s; run: 207 minutes
