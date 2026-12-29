# Cloud landing suite: land-cloud-ninth-whole

## Setup warnings
none

Branch: land-cloud-ninth-whole 4beb54f — test: the whole suite on the whole line, proofs read where they stand and division without a helper in it
First parent: 2db005c; main: d75316b
Areas asked: (none) — whole suite. Areas run: whole suite (502 tests).
Baseline: 7538b47 12 minutes ago: wax tests: 6583 ✓, 287 ✗, 23 ⊘ skipped in 502 tests, 1
This run: wax tests: 6616 ✓, 286 ✗, 23 ⊘ skipped in 502 tests, 1

## NEWLY FAILING (10; all in test_certificates.sh, test_native.sh, test_proof_refusals_wanted, test_proposition_refusals_wanted, test_theory_arithmetic; mostly an extra 'certificates: 0 hit, N unasked, M kernel changed...' line printed before the verdict, i.e. certificates all miss in the cloud run)
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 171 unasked, 578 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 166 unasked, 577 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ refl proves what computes to the same: got "certificates: 0 hit, 136 unasked, 550 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 96 unasked, 534 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 167 unasked, 576 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 176 unasked, 702 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 192 unasked, 579 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 148 unasked, 540 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 168 unasked, 576 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"

NEW lines (test files not in baseline): 0 counted
## NEWLY PASSING: 11
✗ a dividend is its Euclidean quotient times the divisor plus its remainder
✗ a function that gives nothing is no map's, at the user's line
✗ a theorem is proved by the law its `by` names
✗ a theorem is proved by the laws `by` names in parentheses
✗ a theorem is proved by the laws its `by` names, one after the other
✗ a union result type with or, in a := definition
✗ an error in the debug build mode names its file and line
✗ def read_global(): global squared_global; squared_global*squared_global
✗ either_short(x) as int or text := if x > 0 then x else "neg"
✗ global reads the variable as it is when called
✗ the Euclidean remainder is never negative

Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-15c7c6530de4d07f, 7.9M). Setup 54 s. Run 14079 s (~235 min).
Note: a few tests killed by guarded.sh (cap) — see run.txt 'Killed' lines.
