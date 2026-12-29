INCOMPLETE: check checks classes direct_run_proof_steps effects enums functions maps theory theory_arithmetic theory_effects theory_induction theory_measures theory_nested theory_overloads theory_statements theory_values theory_verify 

# wax landing suite: land-cloud-tenth

## Setup warnings
none

- Branch: land-cloud-tenth, 7147db1, "test: the names for repeated phrases, on the ninth batch"; first parent d2dba4c; main 7f7468c
- Areas: cloud-areas line in the commit (not whole suite). Areas asked: see /tmp/asked (copied below). Areas run: those with a test file; run.sh refused the whole call at "no test of classes", so areas without a test file were dropped:  functions classes maps effects enums direct_run_proof_steps theory theory_arithmetic theory_effects theory_induction theory_measures theory_nested theory_overloads theory_statements theory_values theory_verify check checks
- Baseline: c3c3cc1 (64 min old at run): 6568 ✓, 287 ✗ in 502 tests
- This run: wax tests: 1733 ✓, 6 ✗, 6 ⊘ skipped in 52 tests, 7803 s; failed: test_effects_wanted.wax test_errors_wanted.wax wa
- NEWLY FAILING: none
- NEW (file not in baseline): none
- NEWLY PASSING: 279 (baseline reds in test files not run here, mostly; not compared)
- Red lines of this run (all also red in baseline): 6, in test_effects_wanted, test_errors_wanted, wax/test_operators_wanted
- Native wax: built (hello green, 13 ✓); compiler packed: yes (wax1-59a4c68ba1da954f)
- Setup ~72 s; run 130 min (checker_proof/language_proof Lean tests serialized)
- NOT RUN: areas listed under INCOMPLETE
