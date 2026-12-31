# wax landing suite: land-cloud-stack-tip-1231b

## Setup warnings
none

- Branch: land-cloud-stack-tip-1231b, 4244ff9b, "fix: wax verify types what a used module exports only where a law reaches it, unless it builds the program"
- First parent: e5b54056; main: 26b53cf7
- Areas: whole suite (no cloud-areas line); Areas asked: (none); Areas run: all (507 tests, samples ran)
- Baseline: d9f45f19, 86 min old: wax tests: 6822 ✓, 272 ✗, 23 ⊘ in 505 tests
- This run: wax tests: 6849 ✓, 275 ✗, 23 ⊘ skipped in 507 tests, 15369 s; fa ... 15369 s run (~256 min); setup 52 s
- Native wax built: yes (tree's wax1 built, hello green 13 ✓); compiler packed: yes (8.0M)

## NEWLY FAILING (3)
All three: "a proof has no value when the program runs: nothing shows or compares it" at types.wasm/system.wax line 235:35
- ✗ a proposition with a witness stands beside a page's markup (wax/test_direct_run_proof_steps.wax)
- ✗ an enum whose case holds a proof of not p compiles (wax/test_effects.wax)
- ✗ an enum's parameter p is its own, not the p of a library (wax/test_direct_run_proof_steps.wax)
Likely from the branch's "wax verify types what a used module exports" change.

## NEW lines: 0. NEWLY PASSING: 0
