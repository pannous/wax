# Cloud landing suite: land-cloud-twentyseventh-whole

## Setup warnings
none

- Branch: land-cloud-twentyseventh-whole, 624043b "test: the whole suite on the stack before the certify"
- First parent: c38aa66; main: c0af402
- Areas: whole suite (no cloud-areas line). Areas asked: (none); areas run: all. Samples folder present.
- Baseline: 3813c60, 82 minutes old: wax tests: 6663 ✓, 275 ✗, 23 ⊘ skipped in 503 tests, 12937 s; failed: test_R_wanted.
- This run: wax tests: 6693 ✓, 284 ✗, 23 ⊘ skipped in 504 tests, 12406 s; failed: test_R_wanted.
- Native wax: built with the tree (hello green, no build errors reported); compiler packed: yes (/tmp/build.tar.xz, 7.9M)
- Setup 38 s; run 12441 s (~207 min)

## NEWLY FAILING (9; all 'certificates: 0 hit, N unasked, M kernel changed' line printed before expected output, plus one count '2' and one 'Hello'):
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 182 unasked, 573 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 177 unasked, 572 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a standalone wax runs a program and verifies a file with no seed folder beside it: got Hello
✗ refl proves what computes to the same: got "certificates: 0 hit, 147 unasked, 545 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 107 unasked, 529 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 178 unasked, 571 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 187 unasked, 697 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 179 unasked, 571 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"

Files: test_certificates.sh, test_native.sh, test_proof_refusals_wanted.wax, test_proposition_refusals_wanted.wax, test_theory_arithmetic.wax (those holding matching lines)

## NEWLY PASSING: 0

## NEW lines (test files absent from baseline): none checked beyond name comparison; none surfaced
