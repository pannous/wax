# Landing suite: land-cloud-line-whole

## Setup warnings
none

- Branch: land-cloud-line-whole, 1b5c4ee, "test: the whole suite on the line to the seed refresh, without remainder-at-once"
- First parent b140a73; main 449507e
- Areas: whole suite (no cloud-areas line). Areas asked: none. Areas run: all 502 tests.
- Baseline: c3c3cc1 (34 min old): 6568 ✓, 287 ✗ in 502 tests
- This run: 6540 ✓, 295 ✗, 23 skipped in 502 tests, 21938 s
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (build.tar.xz, 7.8M).
- Setup 38 s; run ~366 min.

## NEWLY FAILING (13, by test name)
✗ a bound no hypothesis gives is not Proved
✗ a proof by a module's axioms turns no certificate down in the next run
✗ a second wax verify of a law found by searching turns no certificate down
✗ refl proves what computes to the same
✗ samples/graphics/ez_forest.wax prints its kept text
✗ test_certificates.sh ran to its end
✗ test_theory_verify.wax compiled and ran
✗ wax verify gives each axiom and law its verdict, from any folder
✗ wax verify: a broken law shows its counterexample
✗ wax verify: a law nobody proved is Tested
✗ wax verify: a law over nat is proved by induction
✗ wax verify: a law with its proof is Proved
✗ wax verify: an unproven law shows as Unproven

Mostly the wax verify / proof certificate group (test_theory_verify, test_certificates) plus samples/graphics/ez_forest. Possibly slow-cloud timeouts (guarded.sh caps), not checked.

## NEWLY PASSING (5)
✗ a dividend is its Euclidean quotient times the divisor plus its remainder
✗ a theorem is proved by the law its `by` names
✗ a theorem is proved by the laws `by` names in parentheses
✗ a theorem is proved by the laws its `by` names, one after the other
✗ the Euclidean remainder is never negative
NEW lines (file absent from baseline): not separately computed.
