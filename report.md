# Cloud landing suite: land-cloud-unjudged-proof-3

## Setup warnings
none

Branch: land-cloud-unjudged-proof-3 0184d576 "chore: areas for the cloud"; first parent d151fb9d; origin/main 002dd520
Areas asked: certificates check direct_run_proof_steps hello proof_page proof_wanted records samples theory theory_effects theory_elaborate theory_induction theory_proof_steps theory_statements theory_subtypes theory_values theory_verify theory_verify_wanted verified_build 
Areas run: those (cloud-areas line); run.sh also ran 40 tests incl. the whole theory family
Samples folder present (43 entries).
Baseline: 1ed4849b 4 hours ago: wax tests: 6855 ✓, 275 ✗, 23 ⊘ skipped in 508 tests, 10998 s; fa
This run: wax tests: 68 ✓, 50 ✗, 0 ⊘ skipped in 40 tests, 132 s

ROOT CAUSE (likely): wax/prove/verify.wax does not compile beside the seed: bodies.wax line 375:115 'same_place is defined in variables, which this file does not use' and 'this calls λ ... which wax refuses' (unjudged = nodes_in(body_of(typed)).find(...)). Cascades to test_samples.sh, test_certificates.sh, test_verified_build.sh and the theory/check tests.

Newly failing by name (compared after stripping paths; baseline lines are not file-tagged so some may be same-named baseline reds):
✗ test_certificates.sh exited 1
✗ test_check.wax compiled and ran
✗ test_check_wanted.wax compiled and ran
✗ test_direct_run_proof_steps.wax compiled and ran
✗ test_records.wax compiled and ran
✗ test_samples.sh exited 1
✗ test_theory.wax compiled and ran
✗ test_theory_arithmetic.wax compiled and ran
✗ test_theory_connectives.wax compiled and ran
✗ test_theory_connectives_wanted.wax compiled and ran
✗ test_theory_effects.wax compiled and ran
✗ test_theory_effects_wanted.wax compiled and ran
✗ test_theory_elaborate.wax compiled and ran
✗ test_theory_elaborate_wanted.wax compiled and ran
✗ test_theory_excluded_middle_wanted.wax compiled and ran
✗ test_theory_induction.wax compiled and ran
✗ test_theory_logic.wax compiled and ran
✗ test_theory_measures.wax compiled and ran
✗ test_theory_measures_wanted.wax compiled and ran
✗ test_theory_nested.wax compiled and ran
✗ test_theory_overloads.wax compiled and ran
✗ test_theory_prelude_checked.wax compiled and ran
✗ test_theory_prelude_checked_wanted.wax compiled and ran
✗ test_theory_prelude_numbers.wax compiled and ran
✗ test_theory_proof_steps.wax compiled and ran
✗ test_theory_recursors_wanted.wax compiled and ran
✗ test_theory_statements.wax compiled and ran
✗ test_theory_statements_wanted.wax compiled and ran
✗ test_theory_subtypes.wax compiled and ran
✗ test_theory_subtypes_wanted.wax compiled and ran
✗ test_theory_untyped.wax compiled and ran
✗ test_theory_values.wax compiled and ran
✗ test_theory_verify.wax compiled and ran
✗ test_theory_verify_wanted.wax compiled and ran
✗ test_verified_build.sh exited 1

Newly passing count (baseline reds of files not run mostly): 258 (not meaningful: areas run)
Native wax built: yes (hello green, 7 s); compiler packed: yes (8.0M); setup 35 s; run 132 s
