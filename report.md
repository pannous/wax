# Cloud landing suite: land-cloud-subtype-of-alias-stack

## Setup warnings
none

Branch: land-cloud-subtype-of-alias-stack, 2634120, "test: new types with a condition on the after-release stack"
First parent: 6e2044d (full 6e2044dd1ad8…); origin/main: 336ac72
Areas: cloud-areas line present (not whole suite). Areas asked: hello subtype types overloading matching functions optional records lists rules samples direct_run_proof_steps theory_subtypes format_wanted
Areas run: the same; 37 test files ran, all have result files; none NOT RUN. Samples folder present.
Baseline: 7293cbc, 26 minutes old (main full suite 6429 ✓, 288 ✗ in 501 tests)
This run: wax tests: 1075 ✓, 27 ✗, 3 ⊘ skipped in 37 tests, 1487 s
Failed files: test_functions_wanted, test_optional_wanted, test_subtype_lists_wanted, wax/test_functions, wax/test_overloading_wanted, wax/test_subtype_wanted, wax/test_theory_subtypes, wax/test_theory_subtypes_wanted

NEWLY FAILING (1, a regression not in test/reds.txt):
✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]  (wax/test_functions.wax)

NEW lines: none.
Newly passing: 1 per run.sh ("fixed, green now": test_subtype_wanted.wax: the type of i names the argument before it). A name-level comparison against the whole-suite baseline cannot attribute the other base reds to files, so no further count.
Native wax built: yes (hello green, 13 ✓ in 6 s). Compiler packed: yes (wax1-436d04644d0a5daa, 7.6M).
Setup: 38 s. Run: 25 min.
