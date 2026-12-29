# Cloud landing suite: land-cloud-choice-premise-arm

## Setup warnings
none

- Branch: land-cloud-choice-premise-arm, 3cc3fab "test: cloud areas of choice-premise-arm"; first parent b2957b0; origin/main 449507e
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: certificates checker_proof direct_run_proof_steps language_proof law_runs laws_page laws_wanted proof_page proof_refusals_wanted proof_wanted samples soundness subtype_laws theory_proof_steps theory_recursors_wanted theory_verify theory_verify_wanted 
- Areas run: all 17 asked (every test file has a result; samples ran, samples folder present, test_samples.sh green)
- Baseline: fd740ae (3 hours old) "fix: profile-verify.sh sets the library's values before the tool it samples starts"; its summary: 6444 ✓, 289 ✗, 23 ⊘ in 501 tests (whole suite)
- This run: wax tests: 450 ✓, 37 ✗, 3 ⊘ skipped in 17 tests, 6705 s; failed: test_proof_wanted, test_proof_refusals_wanted, test_theory_recursors_wanted, test_theory_verify, test_theory_verify_wanted
- NEWLY FAILING: none (all 37 red lines are also red in the baseline)
- NEW lines: none
- NEWLY PASSING: 0
- Native wax built: hello green with the tree's compiler (wax1-54525339d1d9d3a0); compiler packed: yes (7.8M)
- Setup: 40 s; run: about 112 min (6705 s, plus Lean builds waiting on job slots)
- Note: the push-trigger branch (land-cloud-law-verdicts-premise) was not taken; the newest unclaimed land-cloud branch by committer date was.
