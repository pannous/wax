# Landing suite: land-cloud-exact-lower-case

## Setup warnings
none

- Branch: land-cloud-exact-lower-case, 2f13f12 "refactor: the type of a decimal is written exact, Exact its other name"; first parent 145ae3f; main 145ae3f
- Areas asked: (none; no cloud-areas line) — whole suite. Areas run: whole suite (497 tests). NOT RUN: none.
- Baseline: 46de255, 39 minutes old (main full-suite). Baseline: 6153 ✓, 319 ✗, 22 ⊘ in 493 tests
- This run: 6221 ✓, 320 ✗, 22 ⊘ skipped in 497 tests, 7080 s (118 min)
- Native wax built / compiler packed: hello green with the tree's compiler; packed wax1-28b905453e566cc9 (5.6M). Samples folder present and run.
- Setup: 50 s

## NEWLY FAILING (8), all in wax/test_native.sh, same cause
Each got has an extra first line "certificates: 0 hit, N unasked, M kernel changed, ..." before the expected verdict, so the output differs only by that line (cold certificate cache in the cloud sandbox is likely; not obviously this commit):
- ✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 128 unasked, 499 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
- ✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 170 unasked, 506 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
- ✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 209 unasked, 671 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
- ✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 202 unasked, 542 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
- ✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 201 unasked, 542 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
- ✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 225 unasked, 547 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
- ✗ refl proves what computes to the same: got "certificates: 0 hit, 169 unasked, 518 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
- ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 206 unasked, 544 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

NEW lines (test files absent from baseline): none found.

## NEWLY PASSING: 7
- ✗ as! forces a value by the wanted type's lossy rule: an int wraps into a byte
- ✗ as! wraps 2^63 into an i64
- ✗ as! wraps an int into an i32: 2^31
- ✗ as! wraps an int into an i32: 2^40
- ✗ fields run together are refused, the fix separating them
- ✗ match mx { 1: 'one' _: 'many' }
- ✗ switch sx { 1: 'one' 2: 'two' default: 'many' }
