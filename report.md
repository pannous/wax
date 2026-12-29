# Cloud landing suite: land-cloud-proof-where-it-stands-3

## Setup warnings
none

Branch: land-cloud-proof-where-it-stands-3 7181580 test: proof-where-it-stands rebased on main; first parent 990e029; main 19d68bc
Areas asked: check check_wanted checker_proof decidability direct_run_proof_steps functions functions_calls hello law_runs laws_page laws_wanted library_page modules samples subtype_laws theory theory_arithmetic theory_connectives theory_connectives_wanted theory_effects theory_effects_wanted theory_elaborate theory_elaborate_wanted theory_excluded_middle_wanted theory_induction theory_logic theory_measures theory_measures_wanted theory_nested theory_overloads theory_prelude_checked theory_prelude_checked_wanted theory_prelude_numbers theory_proof_steps theory_recursors_wanted theory_statements theory_statements_wanted theory_subtypes theory_subtypes_wanted theory_untyped theory_values theory_verify theory_verify_wanted 
Areas run: same, 48 tests (cloud-areas line present, not the whole suite)
Baseline: e5305cb, 2 hours old: wax tests: 6539 ✓, 287 ✗, 23 ⊘ skipped in 502 tests, 1
This run: wax tests: 1164 ✓, 119 ✗, 3 ⊘ skipped in 48 tests, 571
NEWLY FAILING: none (0). NEW lines: 0.
Newly passing: 3 (baseline red, green here, by name):
- a position proved in range from the loop's bounds leaves no check
- a universe never holds itself
- levels do not include each other
Run's own verdict: 1 regression vs test/reds.txt: wax/test_functions.wax: a function that gives nothing is no map's, at the user's line (also red in main's baseline); 2 fixed-green vs reds.txt: test_theory 'the axioms a law rests on', test_theory_verify 'a proposition implies itself by the function giving its proof'.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-ae52313e5c72157a, 7.8M). Setup 33 s; run 5718 s (~95 min).
Note: another run had claimed land-cloud-yaml-laws at the same moment; this run took the next branch.
