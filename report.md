# Cloud landing suite: land-cloud-library-shaped-once-4

## Setup warnings
none

Branch: land-cloud-library-shaped-once-4, 6b079d7 "fix: a kept module holds every line whose reading declares something"; first parent 31f1f6a; main 31f1f6a (origin/main).
Areas: whole suite (no cloud-areas line). Areas asked: none. Areas run: all.
Baseline: 6e73e9a, 2 hours old: 6144 ✓, 320 ✗ in 493 tests.
This run: 6160 ✓, 327 ✗, 22 ⊘ skipped in 493 tests, 5932 s (~99 min).
Native wax built: not checked separately (hello green with the tree's compiler); compiler packed: yes (wax1-9519045cbb002431, 5.3M).
Setup: 41 s. Samples folder present.
Note: test_native.sh and test_language_proof.sh each ran long; one test was killed by the guard (test_native.sh listed failed).

## NEWLY FAILING (8, all `wax verify` output; each got an extra first line "certificates: N hit, ... 1 axiom gone, 3 type changed ..." before the expected text, so the cloud's cold certificate cache may be the cause rather than the branch)
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 457 hit, 127 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question
✗ wax verify: a law with its proof is Proved: got "certificates: 458 hit, 167 unasked, 0 kernel changed, 1 axiom gone, 2 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: a law nobody proved is Tested: got "certificates: 586 hit, 209 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 493 hit, 201 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 493 hit, 200 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
✗ wax verify: a law over nat is proved by induction: got "certificates: 494 hit, 224 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ wax verify: a by in a recursive proof's arm is answered: got no, expected yes
✗ refl proves what computes to the same: got "certificates: 476 hit, 168 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 493 hit, 205 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

Newly failing by name:
✗ a bound no hypothesis gives is not Proved
✗ refl proves what computes to the same
✗ wax verify gives each axiom and law its verdict, from any folder
✗ wax verify: a broken law shows its counterexample
✗ wax verify: a law nobody proved is Tested
✗ wax verify: a law over nat is proved by induction
✗ wax verify: a law with its proof is Proved
✗ wax verify: an unproven law shows as Unproven

## NEW (file absent in baseline): none checked separately

## NEWLY PASSING (1)
✗ test_dev.wax compiled and ran
