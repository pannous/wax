# Cloud landing suite: land-cloud-thirteenth

## Setup warnings
none

- Branch: land-cloud-thirteenth, 4828fc1a, "test: functions with defaults given as values, with the index rule"
- First parent: bd9ba96c; main: 6b051aa5
- Areas: from the commit's `cloud-areas:` line (20 areas; Areas asked = Areas run, all 54 test files ran, no NOT RUN, samples ran)
- Baseline: main test/results.txt at d6b0483b, 18 minutes old (full suite: 6591 ✓, 281 ✗, 23 ⊘ in 502 tests)
- This run: wax tests: 1500 ✓, 113 ✗, 3 ⊘ skipped in 54 tests, 3190 s
- NEWLY FAILING (1; run.sh also lists it as a regression, red and not in test/reds.txt), wax/test_theory_arithmetic.wax:
  ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 191 unasked, 564 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
  (an extra certificates line precedes the expected output)
- NEW lines (file not in baseline): 0
- Newly passing: 7 (of the baseline's reds that ran here):
  a dividend is its Euclidean quotient times the divisor plus its remainder; a theorem is proved by the law its `by` names; a theorem is proved by the laws `by` names in parentheses; a theorem is proved by the laws its `by` names, one after the other; a universe never holds itself; levels do not include each other; the Euclidean remainder is never negative
- Native wax built: yes (tree compiler wax1-3e726a32b1e924a8; hello 13 ✓ in 8 s)
- Compiler packed: yes (7.9M)
- Setup: 35 s; run: 53 min
