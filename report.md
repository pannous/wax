# wax landing suite: land-cloud-spelled-by-words

## Setup warnings
none

- Branch: land-cloud-spelled-by-words, 17e60215, "chore: cloud run of the touched areas"; first parent 69eac5d; main e135642
- Areas: from the commit's cloud-areas line (25 areas). Areas asked: alias certificates data direct_run_proof_steps effects enum functions_calls hello language_proof list matching memory modules packages pattern_matching proof protocols rules samples theory type typed_rules types usage use . Areas run: all 75 test files of those areas produced a result file (areas map to several files by name, e.g. test_samples.sh, test_certificates.sh ran).
- Baseline: e135642, 3 hours old (full suite 6709 ✓, 273 ✗ in 504 tests)
- This run: wax tests: 1749 ✓, 162 ✗, 3 ⊘ skipped in 75 tests, 5772 s (about 96 min)
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-bab768876728e9e2, 7.7M)
- Setup: 45 s

## NEWLY FAILING (9, by name; all in wax/test_certificates.sh and wax/test_proof_refusals_wanted.wax)
Pattern: the output of `wax verify` has an extra first line "certificates: 0 hit, N unasked, M kernel changed, ..." so exact-output checks fail; also the certificate reuse checks report "kernel changed" (650 kernel changed, 0 hit) instead of hits.
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 104 unasked, 651 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
✗ a law by a law of an earlier run turns no certificate down in the next: got certificates: 670 hit, 26 unasked, 4 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 100 unasked, 649 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 99 unasked, 650 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 107 unasked, 777 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 119 unasked, 658 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 78 unasked, 616 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 100 unasked, 650 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"

## NEW lines (test file not in baseline)
none identified

## NEWLY PASSING
118 names are in the baseline's reds and not in this run's; most belong to test files outside the areas run, so the count is not attributable per file for an areas run.
