# Cloud landing suite: land-cloud-joined-twentyseven

## Setup warnings
none

- Branch: land-cloud-joined-twentyseven, bbc9f97, "test: the following batch with a block's own function and an optional new type"
- First parent: 5b41c2d; main: 67aa4c4
- Areas: from the commit's cloud-areas line (21 areas). Areas asked: async_wanted block_page check closure_page direct_run_proof_steps dynamic functions_calls functions_page hello inner_functions_page lambda_page mutability optional_page rules samples subtype_lists_wanted subtype_page subtype_wanted tasks type_page units . Areas run: all of them (every one has a result with ✓/✗ lines). NOT RUN: none.
- Baseline: 28cd9d7 (24 minutes old), full suite: 6249 ✓, 311 ✗ in 497 tests
- This run: wax tests: 711 ✓, 5 ✗, 3 ⊘ skipped in 29 tests, 3102 s
- NEWLY FAILING (vs baseline): none (the 5 reds are in test_subtype_lists_wanted and wax/test_subtype_wanted, both red in the baseline)
- Reds: 
  ✗ an any's value as an optional subtype is the value: got line 48:1: no check takes (text, positive?, int); the nearest:, expected it compiles
  ✗ a parameter's type reads an earlier parameter: an index of the list given: got "/home/user/wax/data/wax-tests/3061/position_met.wax line 2:7: no first takes (list<int>, int); the nearest:\n  first(xs: list, i: where(int, (Call => it (Call >= it 1)))(xs)), line 1 of position_met.wax\n  first(m: m
  ✗ a literal that does not fit its declared word is refused while compiling (wiki/number.md): got "", expected "refused by condition"
  ✗ a list<int> given where a list<nat> is wanted is refused, naming as list<nat>: got no, expected yes
  ✗ a list<int> given where a list of a subtype is wanted, with no as, is refused with a fix-it naming as: got 0, expected 1
- NEW lines (test file not in baseline): none
- Newly passing: 0
- Native wax built: yes (hello green); compiler packed: yes (wax1-97627d46006e1551, 5.7M)
- Setup: 32 s; run: ~52 min
