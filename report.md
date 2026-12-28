# Cloud landing suite: land-cloud-text-row

## Setup warnings
none

- Branch: land-cloud-text-row adaa7d3 — test: the areas a promise and an operation on texts touch
- First parent: 8d5dc1b; main: eb364f8
- Areas: cloud-areas line present (47 areas); Areas asked: certificates check check_wanted direct_run_proof_steps functions_calls hello lambda_page law_runs laws_wanted module_types own_promise proof_refusals_wanted proof_wanted records rules samples subtype_laws text_row theory theory_arithmetic theory_connectives theory_connectives_wanted theory_effects theory_effects_wanted theory_elaborate theory_elaborate_wanted theory_excluded_middle_wanted theory_induction theory_logic theory_measures theory_measures_wanted theory_nested theory_overloads theory_prelude_checked theory_prelude_numbers theory_proof_steps theory_recursors_wanted theory_statements theory_statements_wanted theory_subtypes theory_subtypes_wanted theory_untyped theory_values theory_verify theory_verify_wanted typed_rules types 
- Areas run: all 47 asked have result files (54 test files incl. hello)
- Baseline: 6899916, 67 minutes old (full suite, hourly): wax tests: 6281 ✓, 310 ✗, 23 ⊘ skipped in 500 tests, 21541 s; fa
- This run: wax tests: 1113 ✓, 141 ✗, 3 ⊘ skipped in 54 tests, 5357 s; faile
- Native wax built: yes (installed toolchain, tree built); compiler packed: yes (wax1-a4768ae9152f0376, 5.8M)
- Setup 31 s (toolchain) ; run 89 minutes
- NEWLY FAILING: 8 (all one cause: wax verify now prints an extra stdout/stderr line 'certificates: 0 hit, N unasked, M kernel changed, ...' before the expected output)
```
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 160 unasked, 592 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 153 unasked, 593 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 156 unasked, 590 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 163 unasked, 719 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 179 unasked, 595 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 132 unasked, 549 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 155 unasked, 590 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
```
- NEW lines (file not in baseline): 0 counted separately
- Newly passing: not determinable by name here (the baseline's reds from files that did not run show up as 'passing'; no list given).
