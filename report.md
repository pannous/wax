# Landing suite report: land-cloud-stack-tip-1231e

## Setup warnings
none

- Branch: land-cloud-stack-tip-1231e, ca03f7ba "perf: what the shader translator writes one step deeper is a block, whose value nobody reads"
- First parent: 041a3262; main: f9d75711
- Note: the push that fired this run was land-cloud-laws-filled (724d6222), but it already had a cloud-claim, so the newest unclaimed branch was taken.
- Areas asked: (none) / Areas run: whole suite (no cloud-areas line)
- Baseline: d9f45f19 (15 min old) "wax tests: 6822 ✓, 272 ✗, 23 ⊘ skipped in 505 tests, 9736 s; failed: test_R_wanted.wax test_agnostic_wan"
- This run: wax tests: 6851 ✓, 276 ✗, 23 ⊘ skipped in 507 tests, 9478 s
- Baseline: wax tests: 6822 ✓, 272 ✗, 23 ⊘ skipped in 505 tests
- NEWLY FAILING (4):
  ✗ a proposition with a witness stands beside a page's markup
  ✗ an enum whose case holds a proof of not p compiles
  ✗ an enum's parameter p is its own, not the p of a library
  ✗ the console keeps an enum
  (files: wax/test_direct_run_proof_steps.wax x2, wax/test_effects.wax, wax/test_native.sh; e.g. "a proposition with a witness stands beside a page's markup: got ...system.wax line 235:35: a proof has no value when the program runs..."; "the console keeps an enum: got green")
- NEW test files: not separately counted (507 vs 505 tests)
- NEWLY PASSING: 0
- Native wax built: yes (tree's wax1 built by hello; hello 13 ✓)
- Compiler packed: yes (wax1-d734124e1cb22920, 12M)
- Setup: ~41 s toolchain; run: ~158 min
