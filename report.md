# Cloud landing suite: land-cloud-sixteenth-whole

## Setup warnings
none

- Branch: land-cloud-sixteenth-whole, 38e7076, "test: the whole suite on the batch after the kernel"; first parent 70b9aeb; main 4fad639
- Areas: whole suite (no cloud-areas line). Areas asked: (none); areas run: all, 503 tests. Samples folder present.
- Baseline: 7c8ef60 (2 hours old) "wax full suite 6620 ✓, 281 ✗ ..."
- This run: wax tests: 6643 ✓, 284 ✗, 23 ⊘ skipped in 503 tests, 11164 s; fa
- Baseline: wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 9801 s; fai
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (build.tar.xz 7.9M). Setup ~6 min incl. hello; run 186 min.

## NEWLY FAILING (11)
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 186 unasked, 563 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ test_checker_proof.sh ran to its end: got stopped
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 116 unasked, 520 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 162 unasked, 532 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 196 unasked, 688 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 187 unasked, 562 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 188 unasked, 562 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 206 unasked, 571 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ refl proves what computes to the same: got "certificates: 0 hit, 156 unasked, 536 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 191 unasked, 564 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

(All in the verify/checker-proof family: test_checker_proof.sh stopped, and wax verify output now carries an extra "certificates: 0 hit, N unasked, M kernel changed ..." line before the verdict.)

## NEWLY PASSING (8)
- ✗ a declared index holds the value counted its way
- ✗ a dividend is its Euclidean quotient times the divisor plus its remainder
- ✗ a position meeting brackets is converted to an index
- ✗ a theorem is proved by the law its `by` names
- ✗ a theorem is proved by the laws `by` names in parentheses
- ✗ a theorem is proved by the laws its `by` names, one after the other
- ✗ arithmetic keeps a position a position
- ✗ the Euclidean remainder is never negative

## NEW lines (test files not in baseline)
none
## NOT RUN
none
