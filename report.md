# Cloud landing suite: land-cloud-thirtyfifth-reduce

## Setup warnings
none

- Branch: land-cloud-thirtyfifth-reduce, 26765f9, "test: the joined stack with reduce"; first parent 2200d407 (from commit data; fetch --deepen failed); origin/main 0834086
- Areas: from commit `cloud-areas:` line — hello lists lists_page theory_elaborate theory_arithmetic theory_verify samples. Areas asked = run (9 test files).
- Baseline: 3813c60 (6 hours ago): 6663 ✓, 275 ✗, 23 ⊘ in 503 tests
- This run: 589 ✓, 54 ✗, 3 ⊘ skipped in 9 tests, 1480 s (~25 min); hello alone 13 ✓
- NEWLY FAILING (1): `✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 94 unasked, 661 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"` (wax/test_theory_arithmetic.wax; passed in baseline; also listed by the run as a regression not in test/reds.txt)
- NEW lines (test files absent from baseline): none
- Newly passing: not computed reliably (areas run; whole-baseline diff gives no per-file split)
- Native wax built: yes (hello green); compiler packed: yes (wax1-3af8c14d27b8a22b, 9.1M)
- Setup: ~28 s
