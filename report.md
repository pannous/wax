# Landing suite: land-cloud-stack-tip-1231h

## Setup warnings
none

- Branch: land-cloud-stack-tip-1231h, 1aa9c27d, "fix: a stored list or map that starts empty, and a stored instance, are read back as their type"
- First parent: b89b6682; main: 33b82a72
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all 507 tests. Samples folder present.
- Baseline: d9f45f19, 2 hours ago (chore: wax full suite)
- Summary: wax tests: 6851 ✓, 275 ✗, 23 ⊘ skipped in 507 tests, 15074 s
- Baseline: wax tests: 6822 ✓, 272 ✗, 23 ⊘ skipped in 505 tests, 9736 s
- NEWLY FAILING (3, all in wax/test_check.wax; got text begins "…wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f…"):
  ✗ an enum's parameter p is its own, not the p of a library: got "/home/user/wax/data/wax-tests/wax1-4556faced3495ca0/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-4556faced3495ca0/bin/
  ✗ a proposition with a witness stands beside a page's markup: got "/home/user/wax/data/wax-tests/wax1-4556faced3495ca0/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-4556faced3495ca0/bi
  ✗ an enum whose case holds a proof of not p compiles: got "/home/user/wax/data/wax-tests/wax1-4556faced3495ca0/bin/wax-seed/types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f\n/home/user/wax/data/wax-tests/wax1-4556faced3495ca0/bin/wax-se
- NEW lines: 0 (test files absent from baseline: none seen)
- Newly passing: 0
- Native wax built: yes (hello 13 ✓)
- Compiler packed: yes (wax1-4556faced3495ca0, 8.0M)
- Setup: 33 s toolchain, plus hello; run: ~251 min (15074 s; long tail: certificates, checker_proof)
