INCOMPLETE: native (run.sh skipped test_native.sh: nothing under the native/emit paths changed since origin/main)

# Landing suite: land-cloud-remainder-at-once-4

## Setup warnings
none

- Branch: land-cloud-remainder-at-once-4, 7198190, "fix: % asks for the divisor's sign itself, so its remainder is proved never negative"
- First parent: be6123a; origin/main: bad3e8e
- Areas: from the commit's cloud-areas line (40 areas). Areas asked: certificates checker_proof direct_run_proof_steps functions_calls int_page intervals language_proof law_runs laws laws_page loops math native number_page numbers operator_page operators proof_page rules samples subtype_laws theory theory_arithmetic theory_connectives theory_effects theory_elaborate theory_induction theory_logic theory_measures theory_nested theory_overloads theory_prelude_checked theory_prelude_numbers theory_proof_steps theory_statements theory_subtypes theory_untyped theory_values theory_verify verified_build 
- Areas run: 53 tests ran; all asked areas except native
- Baseline: bad3e8e, 2 hours old (full suite 11197 s)
- This run: wax tests: 1212 ✓, 117 ✗, 3 ⊘ skipped in 53 tests, 5553 s; failed: wax/test_operators_wanted.wax wax/tes
- Baseline: wax tests: 6438 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, 11197 s; failed: test_R_wanted.wax test_agnostic_wa
- NEWLY FAILING: none (all 117 distinct red names are also red in the baseline; matched by test name only, since result lines carry no file name)
- NEW lines: none found
- Newly passing: not determinable per file (names only); no baseline red name that belongs to a file that ran was found green, the 169 baseline-only red names mostly belong to files outside these areas
- Reds are in the theory family (theory, theory_*_wanted, operators_wanted etc.), the same as the baseline
- Native wax built: yes (hello green, toolchain 28 s)
- Compiler packed: yes (wax1-a7f29b92217d29b8, 7.3 MB)
- Run: about 93 minutes (5553 s); lean/theory tests were slow, job-slot waited 600 s once
