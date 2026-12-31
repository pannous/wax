# Cloud landing suite: land-cloud-stack-tip-1231a

## Setup warnings
none

- Branch: land-cloud-stack-tip-1231a, 11724461, "test: an arm knows nothing of what a function reads from a global that changes"
- First parent: dc6804a1; main: bfd90095 at fetch time (d9f45f19 now)
- Areas asked: (none; no cloud-areas line). Areas run: whole suite (507 tests)
- Baseline: d9f45f19 (32 min old at comparison) — wax tests: 6822 ✓, 272 ✗, 23 ⊘ skipped in 505 tests, 9
- This run: wax tests: 6847 ✓, 275 ✗, 23 ⊘ skipped in 507 tests, 1 (~244 min; test_certificates, test_checker_proof, test_theory_verify were the slow ones)
- Samples folder present, test_samples.sh ran.
- Hello green (13 ✓). Native wax built: yes. Compiler packed: yes (8.0M). Toolchain setup ~33 s.

## NEWLY FAILING (3, same cause)
- ✗ a proposition with a witness stands beside a page's markup
- ✗ an enum whose case holds a proof of not p compiles
- ✗ an enum's parameter p is its own, not the p of a library
All three: "types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f ..." (full text in results.txt).

## NEW lines (test files not in baseline)
none counted
## NEWLY PASSING
0
