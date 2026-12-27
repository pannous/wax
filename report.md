# Cloud landing suite: land-cloud-unsettled-result

## Setup warnings
none

- Branch: land-cloud-unsettled-result 82a26ff "fix: an empty list is mapped before a use settles its items' type, xs = []; xs.map(x => x * 2)"
- First parent: f386dc2; origin/main: baacf12
- Areas: from the commit's cloud-areas line (49 tests; whole suite not run)
- Areas asked: closure_page direct_run_proof_steps dynamic functions functions_calls lambda_page lists lists_page rules samples theory theory_arithmetic theory_connectives theory_connectives_wanted theory_effects theory_effects_wanted theory_elaborate theory_elaborate_wanted theory_excluded_middle_wanted theory_induction theory_logic theory_measures theory_measures_wanted theory_nested theory_overloads theory_prelude_checked theory_prelude_checked_wanted theory_prelude_numbers theory_proof_steps theory_recursors_wanted theory_statements theory_statements_wanted theory_subtypes theory_subtypes_wanted theory_untyped theory_values theory_verify theory_verify_wanted types 
- Areas run: all asked, none NOT RUN (samples folder present)
- Baseline: 28cd9d7 (4 hours old) wax tests: 6249 ✓, 311 ✗, 23 ⊘ in 497 tests
- This run: wax tests: 1243 ✓, 119 ✗, 3 ⊘ skipped in 49 tests, 2605 s
- NEWLY FAILING: none (119 distinct red names, all red in the baseline too)
- NEW lines (files not in baseline): none
- Newly passing: 4 (names red in baseline, green here): "a parameter that stays meets a result that is a function";"a position proved in range from the loop's bounds leaves no check";"a universe never holds itself";"levels do not include each other";
- Native wax built: hello green on the tree's compiler (no build errors noted)
- Compiler packed: yes (wax1-7f7b0fe24bd62e53, 5.7M)
- Setup 33 s; run 43.7 min
- Note: the branch trigger named land-cloud-certificate-name-non-ascii-1, but the newest unclaimed branch was this one, taken per the instructions.
