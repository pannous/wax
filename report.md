# Landing suite: land-cloud-stack-tip-1230d

## Setup warnings
none

- Branch: land-cloud-stack-tip-1230d, 36f027a, "chore: the clustering module's head names its labels as they are, from 0"
- First parent: 8984411; main: 0834086
- Areas asked: (none) — whole suite. Areas run: whole suite (504 tests)
- Baseline: e135642 (2 hours ago, at 2e4c941): wax tests: 6709 ✓, 273 ✗, 23 ⊘ skipped in 504 tests, 9
- This run: wax tests: 6725 ✓, 285 ✗, 23 ⊘ skipped in 504 tests, 1
- Samples ran (test_samples.sh result present).
- Native wax built / hello green; compiler packed: yes (7.7M)
- Setup 32 s; run ~208 min (12467 s)

## NEWLY FAILING (12, all verify/certificate output)
Common cause seen in two: wax verify now prints an extra first line "certificates: 0 hit, 78 unasked, 616 kernel changed, ..." before the verdict.
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 100 unasked, 649 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a law by a law of an earlier run turns no certificate down in the next: got certificates: 670 hit, 26 unasked, 4 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 32 unasked, 604 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a standalone wax runs a program and verifies a file with no seed folder beside it: got Hello
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 78 unasked, 616 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 107 unasked, 777 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 99 unasked, 650 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 100 unasked, 650 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 119 unasked, 658 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ refl proves what computes to the same: got "certificates: 0 hit, 72 unasked, 620 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 104 unasked, 651 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

NEW (test file absent from baseline): 0
NEWLY PASSING: 0
