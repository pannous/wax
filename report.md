# Cloud landing suite: land-cloud-block-kernel-no-header

## Setup warnings
none

- Branch: land-cloud-block-kernel-no-header, 1fb153b, "test: the kernel's tests, with a fault: header"
- First parent: c7ed0fb; origin/main: 9358cf3
- Areas: from the commit's cloud-areas line (15 areas, not the whole suite)
- Areas asked: hello kernel_pitfalls_wanted proposition_refusals_wanted quotient_refusals_wanted theory theory_elaborate theory_elaborate_wanted theory_induction theory_logic theory_nested theory_recursors_wanted theory_subtypes theory_verify theory_verify_wanted universe_refusals_wanted 
- Areas run: all 15 asked (33 test files ran; areas with several files, e.g. theory_*, ran each)
- Baseline: 9358cf3, 30 minutes old: wax tests: 6170 ✓, 327 ✗, 22 ⊘ skipped in 494 tests, 6842 s; failed: test_...
- This run: wax tests: 551 ✓, 135 ✗, 0 ⊘ skipped in 33 tests, 1492
- NEWLY FAILING: none (0 of 135 red lines are absent from the baseline's reds, compared by test name)
- NEW lines (files the baseline lacks): none
- NEWLY PASSING: 3: a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other
- Note: the run's own check printed "regressions, red and not in test/reds.txt" for wax/test_proposition_refusals_wanted.wax (refl proves what computes to the same) and wax/test_theory_arithmetic.wax (a bound no hypothesis gives is not Proved); both are red in main's baseline too.
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-b42c8fe53dfb0a40, 5.6M)
- Setup: 27 s; run: about 25 minutes (1492 s)
