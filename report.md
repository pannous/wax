# Cloud landing suite: land-cloud-line-shaped

## Setup warnings
none

- Branch: land-cloud-line-shaped, 144dec1, "test: the library shaped once, on the whole line"; first parent c28a4bc; main 19d68bc
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: 22 (see commit); all produced result files (31 tests ran). Areas run: the same. NOT RUN: none.
- Baseline: e5305cb (3 hours ago) 6539 ✓, 287 ✗ in 502 tests (whole suite, so only comparing by name; "newly passing" counts below are inflated by tests outside the asked areas)
- This run: wax tests: 1083 ✓, 24 ✗, 6 ⊘ skipped in 31 tests, 4988 s; failed: certificates, cli_wanted, modules, native, operators_wanted, proof_refusals_wanted, proposition_refusals_wanted, theory_arithmetic
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-59652ec32adfd767, 7.9M). Setup: 32 s. Run: ~83 min.

## Newly failing (not red in baseline), verbatim
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 164 unasked, 582 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 94 unasked, 539 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 138 unasked, 544 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 174 unasked, 707 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 165 unasked, 581 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 166 unasked, 581 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 190 unasked, 584 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ refl proves what computes to the same: got "certificates: 0 hit, 134 unasked, 555 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 169 unasked, 583 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

Every newly failing line is a "wax verify" test (certificates, theory_arithmetic, proof_refusals, proposition_refusals) whose got-output has an extra first line "certificates: 0 hit, N unasked, M kernel changed, ..." before the expected verdict.

NEW lines (file not in baseline): none identified.
Newly passing by name: 271 (inflated; baseline holds the whole suite, not only these areas).
