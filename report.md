# Landing suite: land-cloud-typed-names

## Setup warnings
none

Branch: land-cloud-typed-names ca8bba3b — test: names typing writes in certificates
First parent: a84d3715; main: 0e0eba41
Areas asked: certificates proof_refusals_wanted modules library_modules theory laws
INCOMPLETE: library_modules (no test of that name exists; the other 5 areas ran as an areas run, cloud-areas line present)
Areas run: certificates proof_refusals_wanted modules theory laws (34 test files)
Baseline: main test/results.txt, 988b4ea5, 4 hours old
wax tests: 776 ✓, 120 ✗, 0 ⊘ skipped in 34 tests, 3074 s; failed: wax/test_certificates.sh wax/test_modules.wax wax/test_proof_refusals_wanted.wax wax/test_theory.wax wax/test_theory_arithmetic.wax wax/test_theory_connectives.wax wax/test_theory_connectives_wanted.wax wax/test_theory_effects.wax wax/test_theory_effects_wanted.wax wax/test_theory_elaborate.wax wax/test_theory_elaborate_wanted
Baseline summary: wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 9801 s; failed: test_R_wanted.wax test_agnostic_wanted.wax te

NEWLY FAILING (8; each also listed by run.sh as red and not in test/reds.txt):
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 603 hit, 93 unasked, 0 kernel changed, 0 axiom gone, 0 type changed, 2 value changed, 0 other question
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ wax verify: a law with its proof is Proved: got "certificates: 569 hit, 73 unasked, 0 kernel changed, 0 axiom gone, 0 type changed, 2 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: a law nobody proved is Tested: got "certificates: 695 hit, 100 unasked, 0 kernel changed, 0 axiom gone, 0 type changed, 2 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 603 hit, 93 unasked, 0 kernel changed, 0 axiom gone, 0 type changed, 2 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 603 hit, 94 unasked, 0 kernel changed, 0 axiom gone, 0 type changed, 2 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
✗ wax verify: a law over nat is proved by induction: got "certificates: 606 hit, 114 unasked, 0 kernel changed, 0 axiom gone, 0 type changed, 2 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ wax verify: a by in a recursive proof's arm is answered: got no, expected yes
✗ a bound no hypothesis gives is not Proved: got "certificates: 602 hit, 98 unasked, 0 kernel changed, 0 axiom gone, 0 type changed, 2 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

NEW (file not in baseline): not determined (no file mapping in the baseline lines); 112 of 120 red lines are in the baseline.
NEWLY PASSING: 1 per run.sh: wax/test_proof_refusals_wanted.wax: an axiom is reported
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (8.1 MB). Setup 44 s. Run 51 min (3074 s).
