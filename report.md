# Cloud landing suite: land-cloud-stack-tip-1231f

## Setup warnings
none

- Branch: land-cloud-stack-tip-1231f, 7ae3be6e, "perf: what the shader translator writes one step deeper is a block, whose value nobody reads"
- First parent: b0f93fbf; main: 33b82a72
- Areas: whole suite (no cloud-areas line). Areas asked: none; Areas run: all. Samples folder present (43 entries).
- Baseline: d9f45f19 (66 min old, full suite at bfd9009)
- Baseline: wax tests: 6822 ✓, 272 ✗, 23 ⊘ in 505 tests, 9736 s
- This run:  wax tests: 6851 ✓, 276 ✗, 23 ⊘ skipped in 507 tests, 12700 s

## NEWLY FAILING (4, by test name; 276 red vs 272 in base)
✗ a proposition with a witness stands beside a page's markup: got "/home/user/wax/data/wax-tests/wax1-d734124e1cb22920/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-d734124e1cb22920/bi
✗ an enum whose case holds a proof of not p compiles: got "/home/user/wax/data/wax-tests/wax1-d734124e1cb22920/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-d734124e1cb22920/bin/wax-se
✗ an enum's parameter p is its own, not the p of a library: got "/home/user/wax/data/wax-tests/wax1-d734124e1cb22920/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-d734124e1cb22920/bin/
✗ the console keeps an enum: got green

Three of these are in wax/test_check.wax or similar proof-related files (data/wax-tests/wax/test_check.wax, test_direct_run_proof_steps, test_effects, test_native.sh hold them); the shared error is "a proof has no value when the program runs" at types.wasm/system.wax line 235:35. "the console keeps an enum": got green.

## NEWLY PASSING: 0
NEW (test file not in baseline) lines: not computed (the baseline's file naming differs from this run's result files; the 2 extra tests are not identified).

- Native wax built: yes (hello green, no build errors)
- Compiler packed: yes (wax1-d734124e1cb22920, 8.0M)
- Setup: toolchain script ok (~few min); run: 12700 s (~212 min)
