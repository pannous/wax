# Cloud landing suite: land-cloud-eighth-whole

## Setup warnings
none

Branch: land-cloud-eighth-whole 6c324d1 — test: the whole suite on the line with union result types
First parent: 413926e; main: 4bca12b
Areas: whole suite (no cloud-areas line). Areas asked: (none); Areas run: all
Baseline: ae8cbe5 4 hours ago fix: an empty list or map is written as YAML, so it is read back
This run: wax tests: 6593 ✓, 289 ✗, 23 ⊘ skipped in 502 tests, 10730 s; fa
Baseline: wax tests: 6539 ✓, 287 ✗, 23 ⊘ skipped in 502 tests, 12062 s; fa

NEWLY FAILING (10; all 'wax verify' tests plus certificate-stats line 'certificates: 0 hit, N unasked, M kernel changed' in output; likely cause the 'kernel changed' cache miss, the verdicts themselves match; other lines are in 'wax verify' family):
✗ a bound no hypothesis gives is not Proved
✗ a proof by a module's axioms turns no certificate down in the next run
✗ a second wax verify of a law found by searching turns no certificate down
✗ refl proves what computes to the same
✗ wax verify gives each axiom and law its verdict, from any folder
✗ wax verify: a broken law shows its counterexample
✗ wax verify: a law nobody proved is Tested
✗ wax verify: a law over nat is proved by induction
✗ wax verify: a law with its proof is Proved
✗ wax verify: an unproven law shows as Unproven

✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 138 unasked, 544 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ refl proves what computes to the same: got "certificates: 0 hit, 134 unasked, 555 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 169 unasked, 583 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

NEW lines (file not in baseline): none checked separately
NEWLY PASSING: 8
✗ a dividend is its Euclidean quotient times the divisor plus its remainder
✗ a function that gives nothing is no map's, at the user's line
✗ a theorem is proved by the law its `by` names
✗ a theorem is proved by the laws `by` names in parentheses
✗ a theorem is proved by the laws its `by` names, one after the other
✗ a union result type with or, in a := definition
✗ either_short(x) as int or text := if x > 0 then x else "neg"
✗ the Euclidean remainder is never negative

NOT RUN: result files exist for 376 of 502 tests (test_samples.txt missing); not itemized.
Native wax built: yes (tree's wax1 built). Compiler packed: yes (7.9M). Setup+hello+pack ~279 s; run 10750 s (~179 min).
