# Cloud landing suite: land-cloud-own-promise-rebased

## Setup warnings
none

- Branch: land-cloud-own-promise-rebased df94929 "test: the areas a promise touches, on main with the axioms' own types"
- First parent: 057eab5; main: eb364f8
- Areas: from the commit's cloud-areas line (44 areas)
- Areas asked: certificates check check_wanted direct_run_proof_steps functions_calls lambda_page law_runs laws_wanted module_types own_promise proof_refusals_wanted proof_wanted records rules samples subtype_laws theory theory_arithmetic theory_connectives theory_connectives_wanted theory_effects theory_effects_wanted theory_elaborate theory_elaborate_wanted theory_excluded_middle_wanted theory_induction theory_logic theory_measures theory_measures_wanted theory_nested theory_overloads theory_prelude_checked theory_prelude_numbers theory_proof_steps theory_recursors_wanted theory_statements theory_statements_wanted theory_subtypes theory_subtypes_wanted theory_untyped theory_values theory_verify theory_verify_wanted typed_rules types 
- Areas run: all of them (52 test files ran, incl. extras); NOT RUN: none
- Baseline: eb364f8, 5 hours old, whole suite: 6342 ✓, 302 ✗ in 500 tests
- Summary: wax tests: 1097 ✓, 141 ✗, 3 ⊘ skipped in 52 tests, 4399 s; failed: test_proof_wanted.wax wax/test_certif
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (wax1-cfb8fabaa0ecaab0, 9.4M)
- Setup: 42 s; run: 73 min

## NEWLY FAILING (8, by name vs baseline)
Cause: every wax verify output has an extra first line `certificates: 0 hit, N unasked, M kernel changed, ...` before the expected line (test_theory_verify, test_theory_verify_wanted, test_certificates, test_proof_refusals_wanted); the certificates test also got 2 where 0 expected.
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 153 unasked, 593 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 132 unasked, 549 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 163 unasked, 719 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 156 unasked, 590 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 155 unasked, 590 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 179 unasked, 595 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 160 unasked, 592 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

## NEW (test file not in baseline): none identified

## NEWLY PASSING: 3
a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other

Total red lines: 141 (baseline 302, whole suite).
