# Landing suite: land-cloud-own-certificate-stale-1

## Setup warnings
none

- Branch: land-cloud-own-certificate-stale-1, df13ab7, "fix: wax verify takes every certificate its last run wrote"
- First parent: 30820bf; origin/main: 30820bf
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: answers certificates direct_run_proof_steps hello law_runs rules samples subtype_laws theory_arithmetic theory_verify
- Areas run: all of them (plus test_theory_verify_wanted, which belongs to theory_verify). Nothing NOT RUN; samples folder present.
- Baseline: 9358cf3, 52 minutes old: `wax tests: 6170 ✓, 327 ✗, 22 ⊘ skipped in 494 tests, 6842 s`
- This run: `wax tests: 394 ✓, 21 ✗, 3 ⊘ skipped in 12 tests, 2833 s; failed: wax/test_theory_arithmetic.wax wax/test_theory_verify.wax wax/test_theory_verify_wanted.wax`
- NEWLY FAILING: none (all 21 red names are also red in the baseline)
- NEW lines (file absent from baseline): none seen
- NEWLY PASSING: none within the files that ran (the raw comm count of 304 only reflects the baseline's other files)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-a985f258b6c198a8, 5.7M)
- Setup: 30 s; run: about 47 minutes
