INCOMPLETE: verify (no test file or area named "verify"; run.sh printed "no test of verify" and the rest was run without it)

# Cloud landing suite: land-cloud-value-reassigns

## Setup warnings
none

- Branch: land-cloud-value-reassigns, 5727de0, "test: the areas of a value that changes the code around it"
- First parent: 7e194c5; origin/main: 336ac72
- Areas: cloud-areas line present (not whole suite)
- Areas asked: certificates direct_run_proof_steps effects functions_calls law_runs laws_page proof_page proposition_page rules samples theory theory_arithmetic theory_effects theory_elaborate theory_induction theory_logic theory_measures theory_proof_steps theory_statements theory_subtypes theory_verify verify 
- Areas run: all asked except verify (41 tests)
- Baseline: 7293cbc, 6 minutes old, "wax full suite 6429 ✓, 288 ✗ in 501 tests" (full-suite baseline: not restricted per file, so names compared across the whole baseline)
- This run: wax tests: 945 ✓, 141 ✗, 3 ⊘ skipped in 41 tests, 4082 s
- Baseline summary: wax tests: 6429 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, 10902 s

## NEWLY FAILING (7, by test name)
✗ a proof by a module's axioms turns no certificate down in the next run: got 0
✗ assume, statement by reason, contradiction of assumption, and ☑ prove not P(1): got 0, expected 1
✗ full √2 irrationality proof verifies in the kernel: got 0, expected 1
✗ law of arg supplies the value parameter in a proof step: got 0, expected 1
✗ the √2 proof with 2b² and 4k² verifies: got 0, expected 1
✗ ∃a,b:int with ∧ unpacks both witnesses and projects conjuncts: got 0, expected 1
✗ ∃k:int unpacks witness and dependent hypothesis into scope: got 0, expected 1

run.sh's own list of regressions (red and not in test/reds.txt) names the same 7, all in test_theory_proof_steps, test_direct_run_proof_steps and test_certificates.sh.

## NEW lines (test file absent from baseline)
not separately determined (result lines carry no file name); none seen in the name comparison.

## NEWLY PASSING: 3
a position proved in range from the loop's bounds leaves no check
a universe never holds itself
levels do not include each other
(run.sh also lists as fixed: "the axioms a law rests on", "a proposition implies itself by the function giving its proof")

## NOT RUN
verify (no such test)

- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-b88206e953c7d092, 7.3M)
- Setup: 50 s (includes hello)
- Run: ~68 minutes
