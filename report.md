# Cloud landing suite: land-cloud-joined-fifteen

## Setup warnings
none

- Branch: land-cloud-joined-fifteen 684db67 — chore: cloud run of the next six branches on main 145ae3fb, whole suite
- First parent: e46bf4d; main: 145ae3f
- Areas asked: (none; whole suite). Areas run: whole suite (497 tests)
- Baseline: 46de255, 42 minutes old: wax tests: 6153 ✓, 319 ✗, 22 ⊘ skipped in 493 tests, 9283 s; fai
- This run: wax tests: 6233 ✓, 319 ✗, 22 ⊘ skipped in 497 tests, 7410 s; fai
- Native wax built: yes (hello 13 ✓); compiler packed: yes (5.6M)
- Setup 31 s; run ~123 min

## NEWLY FAILING (8)
```
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 129 unasked, 503 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 171 unasked, 510 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 210 unasked, 672 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 203 unasked, 543 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 202 unasked, 543 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 226 unasked, 548 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ refl proves what computes to the same: got "certificates: 0 hit, 170 unasked, 519 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 207 unasked, 545 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
```
Pattern: each now prints an extra line 'certificates: 0 hit, N unasked, M kernel changed…' before the verdict (prover/verify tests).

## NEW lines: 0

## NEWLY PASSING (8)
✗ as! forces a value by the wanted type's lossy rule: an int wraps into a byte
✗ as! wraps 2^63 into an i64
✗ as! wraps an int into an i32: 2^31
✗ as! wraps an int into an i32: 2^40
✗ fields run together are refused, the fix separating them
✗ match mx { 1: 'one' _: 'many' }
✗ switch sx { 1: 'one' 2: 'two' default: 'many' }
✗ the type of i names the argument before it
