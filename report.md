# Landing suite: land-cloud-joined-four

## Setup warnings
none

- Branch: land-cloud-joined-four, 97c6b53, "the four waiting branches joined, whole suite"; first parent 9f4fe40; origin/main bc48b51 (at the time of the check)
- Areas: whole suite (no cloud-areas line). Areas asked: (none). Areas run: all, 495 tests. Samples folder present.
- Baseline: 6e73e9a, 2 hours old: 6144 ✓, 320 ✗ in 493 tests
- This run: wax tests: 6151 ✓, 329 ✗, 21 ⊘ skipped in 495 tests, 9262 s (the first attempt was lost to a worker restart; this is the second run, about 155 min)
- Native wax built: hello green with the tree's compiler. Compiler packed: yes (wax1-568f3ab9012472d1, 5.6M)
- Setup: 35 s

## NEWLY FAILING (9)
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 148 unasked, 601 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
✗ a standalone wax runs a program and verifies a file with no seed folder beside it: got Hello
✗ refl proves what computes to the same: got "certificates: 0 hit, 113 unasked, 573 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 87 unasked, 539 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 144 unasked, 599 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 153 unasked, 726 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 167 unasked, 604 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 129 unasked, 546 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 143 unasked, 599 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"

All 8 verify/refl lines show the same cause: a new first output line "certificates: 0 hit, N unasked, M kernel changed, ..." printed before the expected output. One more: the standalone wax test got only "Hello".

## NEWLY PASSING: 0
## NEW lines (file not in baseline): none counted
