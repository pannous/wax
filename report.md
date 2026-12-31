# Cloud landing suite: land-cloud-stack-tip-1231d

## Setup warnings
none

- Branch: land-cloud-stack-tip-1231d, b122173d, fix: what a used module changes is listed once, and the types module's functions list nothing, so a loop that prints keeps what is known
- First parent: ffa624ab; origin/main: f9d75711
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all 507 tests.
- Baseline: d9f45f19, 76 minutes old
- This run: wax tests: 6851 ✓, 276 ✗, 23 ⊘ skipped in 507 tests, 13421 s; failed: test_R_wanted.wax test_agnostic_wa
- Baseline: wax tests: 6822 ✓, 272 ✗, 23 ⊘ skipped in 505 tests, 9736 s; failed: test_R_wanted.wax test_agnostic_wan
- NEWLY FAILING (4):
  ✗ a proposition with a witness stands beside a page's markup: got "/home/user/wax/data/wax-tests/wax1-4454b81d77d5b162/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-4454b81d77d5b162/bi
  ✗ an enum whose case holds a proof of not p compiles: got "/home/user/wax/data/wax-tests/wax1-4454b81d77d5b162/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-4454b81d77d5b162/bin/wax-se
  ✗ an enum's parameter p is its own, not the p of a library: got "/home/user/wax/data/wax-tests/wax1-4454b81d77d5b162/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-4454b81d77d5b162/bin/
  ✗ the console keeps an enum: got green
  (first three: wax-seed types.wasm/system.wax line 235:35 'a proof has no value when the program runs' error, in test_direct_run_proof_steps / test_native.sh; the console one is 'got green' in test_native.sh)
- NEW lines (file absent from baseline): 0 detected
- Newly passing: 0
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-4454b81d77d5b162, 8.0M)
- Setup: ~397 s; run: ~224 min (13451 s)
