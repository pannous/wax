# Landing suite: land-cloud-own-promise

## Setup warnings
none

- Branch: land-cloud-own-promise, eb5f707 "test: the areas a promise touches"; first parent 6f101cd; origin/main 1bf7477
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: 52 (all ran, none missing). Areas run: all 52. NOT RUN: none. Samples ran (0 red).
- Baseline: 021e2af (2 hours old) full suite: 6295 ✓, 309 ✗, 23 skipped (compared by test name; not restricted to the areas run, so the newly-passing count of 174 is inflated by tests outside these areas)
- This run: 1089 ✓, 142 ✗, 3 skipped in 52 tests, 5697 s
- NEWLY FAILING (9, regressions not in test/reds.txt):
  - wax/test_certificates.sh: a proof by a module's axioms turns no certificate down in the next run
  - wax/test_certificates.sh: a second wax verify of a law found by searching turns no certificate down
  - wax/test_certificates.sh: test_certificates.sh ran to its end
  - wax/test_proof_refusals_wanted.wax: wax verify: a broken law shows its counterexample
  - ... a law nobody proved is Tested / a law over nat is proved by induction / a law with its proof is Proved / an unproven law shows as Unproven
  - wax/test_theory_arithmetic.wax: a bound no hypothesis gives is not Proved
- Fixed, green now: wax/test_proof_refusals_wanted.wax: an axiom is reported
- Newly passing: 174 (unrestricted, see above)
- Native wax built: yes. Compiler packed: yes (wax1-6ed6b3abbf7c9308). Setup 43 s. Run 95 min.
- Note: job-slot waits of 600 s occurred; the prover (verify/check) compiles were slow on this box.
