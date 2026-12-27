# Cloud landing suite: land-cloud-block-kernel

## Setup warnings
none

- Branch: land-cloud-block-kernel, bcb7678 "test: the kernel's tests, as it is"; first parent c7ed0fb; origin/main 9358cf3
- Areas asked (cloud-areas line): hello kernel_pitfalls_wanted proposition_refusals_wanted universe_refusals_wanted quotient_refusals_wanted theory theory_nested theory_logic theory_elaborate theory_elaborate_wanted theory_induction theory_recursors_wanted theory_subtypes theory_verify theory_verify_wanted
- Areas run: those plus dependents the runner pulled in (33 tests, e.g. theory_arithmetic, theory_connectives, theory_effects, theory_untyped, theory_overloads, theory_statements...); all asked areas have result files. Not the whole suite.
- Baseline: 9358cf3 (37 min old) "chore: wax full suite 6170 ✓, 327 ✗, 22 ⊘ skipped in 494 tests"
- This run: wax tests: 551 ✓, 135 ✗, 0 ⊘ skipped in 33 tests, 1882 s
- NEWLY FAILING: none (all 135 red names also red in the baseline)
- NEW lines: 0
- NEWLY PASSING: not determinable per file against the whole-suite baseline (190 baseline reds outside the files run); none claimed.
- The runner's own "red and not in test/reds.txt" lines (also red in the baseline): wax/test_proposition_refusals_wanted.wax: refl proves what computes to the same; wax/test_theory_arithmetic.wax: a bound no hypothesis gives is not Proved
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-b2ae199b7ee7231e, 5.6M)
- Setup: 30 s; run: ~31 min
