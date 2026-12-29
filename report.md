# Cloud landing suite: land-cloud-narrowed-reads-2

## Setup warnings
none

- Branch: land-cloud-narrowed-reads-2, ab65df2, "test: narrowed-reads, the areas of test/wax, in the cloud"; first parent 93ab360; main 6b051aa
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: 45 names (quotient/subtype/theory families, functions, law_runs, direct_run_proof_steps). Areas run: all of them (subtype_laws ran as subtype_laws.sh; the functions area ran its 5 test files plus hello). Nothing missing, nothing NOT RUN, samples folder present.
- Baseline: c3c3cc1, 2 hours old, full suite: 6568 ✓, 287 ✗ in 502 tests
- This run: 1129 ✓, 134 ✗, 0 ⊘ in 45 tests, 2655 s (44 min)
- NEWLY FAILING: 0
- NEW (test files not in baseline): 0
- Newly passing: the by-name count is 151, but it is inflated because the baseline's reds from tests this run did not run are included, so I did not list them. Three "fixed, green now" lines the run itself printed (test/wax/run.sh --known records them in test/reds.txt): test_subtype_wanted "the type of i names the argument before it"; wax/test_theory "the axioms a law rests on"; wax/test_theory_verify "a proposition implies itself by the function giving its proof".
- Failed files: test_functions_wanted, test_quotient_wanted, test_subtype_lists_wanted, wax/test_quotient_refusals_wanted, wax/test_subtype_wanted, and the wax/test_theory* family (theory, arithmetic, connectives(+wanted), effects(+wanted), elaborate(+wanted), excluded_middle_wanted, induction, logic, overloads, prelude_checked(+wanted), recursors_wanted, statements, subtypes(+wanted), untyped, verify, verify_wanted). All are in the baseline's reds too.
- Native wax built: hello was green on the tree's compiler; no build errors noted.
- Compiler packed: yes (wax1-e95ff26ccf373033, 7.8M)
- Setup: 38 s; run: 44 min
