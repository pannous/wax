# wax landing suite: land-cloud-thirtyfirst-shift

## Setup warnings
none

- Branch: land-cloud-thirtyfirst-shift, b763f7fd "test: unsigned-shift on the new main"; first parent 8e9cc95d; main 0ead9dab
- Areas: cloud-areas line in the commit (not whole suite)
- Areas asked: bits checker_proof color fractions hash language_proof numbers numbers_written random sound theory_arithmetic
- Areas run: the same (15 tests)
- Baseline: 3813c600, 6 hours old (full suite 6663 ✓, 275 ✗; not comparable by count)
- Summary: wax tests: 260 ✓, 2 ✗, 4 ⊘ skipped in 15 tests, 5352 s; failed: wax/test_theory_arithmetic.wax
- NEWLY FAILING (1; the run also lists it as "regression, red and not in test/reds.txt"):
  ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 108 unasked, 647 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"  (baseline had it passing)
- Other red in test_theory_arithmetic: "an index in its range keeps its predecessor in range, Proved: got "predecessor: Untested", expected "predecessor: Proved"" (also red in baseline, not new)
- NEW lines: none. Newly passing: none among the files that ran.
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-70f52ce247999cde, /tmp/build.tar.xz)
- Setup ~ 9 min; run 5352 s (~89 min), long because of lean proofs.
