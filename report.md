# Cloud landing suite: land-cloud-equation-step-refused

## Setup warnings
none

- Branch: land-cloud-equation-step-refused @ 116f736 — fix: a proof of an equation fits an equation whose sides are proved equal, so an equation of numbers is proved by induction
- First parent: 044a081; main: 7293cbc
- Areas: cloud-areas line present (37 areas), not the whole suite
- Areas asked: check direct_run_proof_steps enum_page functions_calls hello pattern_matching_page proof_page rules samples theory theory_arithmetic theory_connectives theory_connectives_wanted theory_effects theory_effects_wanted theory_elaborate theory_elaborate_wanted theory_excluded_middle_wanted theory_induction theory_logic theory_measures theory_measures_wanted theory_nested theory_overloads theory_prelude_checked theory_prelude_checked_wanted theory_prelude_numbers theory_proof_steps theory_recursors_wanted theory_statements theory_statements_wanted theory_subtypes theory_subtypes_wanted theory_untyped theory_values theory_verify theory_verify_wanted 
- Areas run: all 37 (39 test files incl. check_wanted, hello); none NOT RUN. Samples ran (test_samples.sh green).
- Baseline: 7293cbc (86 min old) — wax tests: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests
- This run: wax tests: 946 ✓, 116 ✗, 3 ⊘ skipped in 39 tests, 3367 s (~56 min)
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (7.3M)
- Setup: 32 s

## NEWLY FAILING (2)
✗ wax/test_check.wax: a proof of a name's value is refused once the name holds another, the refusal naming the name
✗ wax/test_check_wanted.wax: a proof of another statement is refused where a function's body passes it
(both "red and not in test/reds.txt")

## NEW lines: none

## NEWLY PASSING: 3
- a position proved in range from the loop's bounds leaves no check
- a universe never holds itself
- levels do not include each other
(run also reports fixed-green: wax/test_theory.wax "the axioms a law rests on"; wax/test_theory_verify.wax "a proposition implies itself by the function giving its proof")
The other 114 reds are old reds, also red in the baseline.
