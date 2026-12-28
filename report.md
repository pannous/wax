# Cloud landing suite: land-cloud-value-reassigns-2

## Setup warnings
none

- Branch: land-cloud-value-reassigns-2, 0f34af8 "test: the areas of a value that changes the code around it"; first parent 2724b30; origin/main 336ac72 (note: the push that fired this run was land-cloud-wiki-lists; per the instructions the newest unclaimed branch was taken, which is this one; wiki-lists is still unclaimed)
- Areas: from the commit's cloud-areas line (not whole suite). Areas asked: certificates direct_run_proof_steps effects functions functions_calls functions_page law_runs laws_page loops proof_page proposition_page rules samples theory theory_arithmetic theory_effects theory_elaborate theory_induction theory_logic theory_measures theory_proof_steps theory_statements theory_subtypes theory_verify . Areas run: all of them have result files (47 tests).
- Baseline: 7293cbc, 42 minutes old, "6429 ✓, 288 ✗ in 501 tests" (full suite)
- This run: 1132 ✓, 137 ✗, 3 ⊘ skipped in 47 tests, 3677 s
- NEWLY FAILING: 0 (137 distinct red test names, all already red in the baseline)
- NEW lines (test file absent in baseline): none found by name compare
- NEWLY PASSING: not computed per file (the baseline names carry no file; 149 baseline-only names are mostly from tests outside the areas). Two tests the run reports as "fixed, green now": wax/test_theory.wax "the axioms a law rests on", wax/test_theory_verify.wax "a proposition implies itself by the function giving its proof".
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-0dddad884b3c7603, 7.2M)
- Setup: 28 s toolchain; run 61 min
