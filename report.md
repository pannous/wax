# Landing suite report
## Setup warnings
none
Branch: land-cloud-stack-tip-1231m d0d419ba — fix: two numbers make an exact number in lowest terms without use exact too
First parent: 6dfc1fde; main: dd002240
Areas asked: (none) — whole suite. Areas run: whole suite (508 tests)
Baseline: d9f45f19 (2 hours old): wax tests: 6822 ✓, 272 ✗, 23 ⊘ skipped in 505 tests, 9736 s; failed: test_
This run: wax tests: 6868 ✓, 275 ✗, 23 ⊘ skipped in 508 tests, 9860 s; failed: test_ ... 9860 s
NEWLY FAILING (3), all with the same cause: seed types.wasm/system.wax line 235:35 'a proof has no value when the program runs'
  ✗ a proposition with a witness stands beside a page's markup
  ✗ an enum whose case holds a proof of not p compiles
  ✗ an enum's parameter p is its own, not the p of a library
NEW lines: 0. Newly passing: 0.
Native wax built: yes (no build errors seen). Compiler packed: yes (wax1-e841f058e0bb9210, 8.0M).
Setup: 30 s. Run: ~164 min.
