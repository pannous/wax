# Cloud landing suite: land-cloud-literals-door-logic

## Setup warnings
none

- Branch: land-cloud-literals-door-logic, 6b8a2188, "test: the cloud's run of literals-door-logic"; first parent 15779a85; main c80e02b6
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: check checker_proof language_proof proof theory . Areas run: the same (35 tests ran, theory/proof/check/language_proof/checker_proof). Note: samples not asked.
- Baseline: 7b25a359, 25 minutes old at the time (full suite): "6873 ✓, 275 ✗, 23 ⊘ skipped in 508 tests"
- This run: wax tests: 800 ✓, 131 ✗, 0 ⊘ skipped in 35 tests, 6993 s (≈116 min wall). Failing files: test_proof_wanted, test_proof_refusals_wanted, and many wax/test_theory_* (see run.txt).
- Hello: green (13 ✓). Native wax: built/ok (no build errors noted). Compiler packed: yes (8.0M).
- Run was slow: language_proof / checker_proof lean runs dominate.

## NEWLY FAILING (6; passing in baseline)
All six are `wax verify` outputs that now have an extra first line "certificates: 0 hit, N unasked, M kernel changed, 0 axiom gone, ..." before the expected text (likely an effect of a cold certificate cache in the fresh cloud checkout, or a branch change; unverified):
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 96 unasked, 601 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 124 unasked, 760 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 118 unasked, 639 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 119 unasked, 639 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 139 unasked, 649 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 123 unasked, 640 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

Also a red whose name matches the baseline's but with different text: "wax verify: a by in a recursive proof's arm is answered: got no, expected yes" (red in baseline too, not counted as new).

## NEW lines (file not in baseline): not separately computed
## Newly passing: ~2 by name within the areas run (a universe never holds itself; levels do not include each other). The other base reds were outside the areas run.
