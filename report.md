# Cloud landing suite: land-cloud-map-and-each-1

## Setup warnings
none

- Branch: land-cloud-map-and-each-1, 4bc24d7 "test: areas of map-and-each on main"; first parent aa2db78; main 32efa78
- Areas: from the commit's cloud-areas line (49 areas). Areas asked: all 49 (copied from the commit); areas run: all 49 (77 test files incl. _wanted/sh siblings); NOT RUN: none. Samples folder present and test_samples.sh ran.
- Baseline: 44ee516, 50 minutes old: 6417 ✓, 300 ✗, 23 ⊘ in 501 tests (full suite)
- This run: 1771 ✓, 154 ✗, 3 ⊘ skipped in 76 tests, 5044 s
- NEWLY FAILING (by test name vs baseline): none
- NEW lines (files absent from baseline): none seen
- NEWLY PASSING: not attributable (baseline results lack file tags; the 144 base-only reds belong mostly to files not run here)
- Fixed-and-green notes from the run: wax/test_theory.wax "the axioms a law rests on"; wax/test_theory_verify.wax "a proposition implies itself by the function giving its proof"
- Failing files: test_effects_wanted, test_functions_wanted, test_proof_wanted, wax/test_effects, effects_refusals_wanted, overloading_wanted, theory, theory_arithmetic, theory_connectives(+wanted), theory_effects(+wanted), theory_elaborate(+wanted), theory_excluded_middle_wanted, theory_induction, theory_logic, theory_overloads, theory_prelude_checked(+wanted), theory_recursors_wanted, theory_statements, theory_subtypes(+wanted), theory_untyped, theory_verify(+wanted) — all already red on baseline
- Native wax built: hello passed (no build errors noted); compiler packed: yes (wax1-2a15b9708dd7c4bf, 7.3M)
- Setup: 49 s; run: 84 min
