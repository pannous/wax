# Cloud landing suite: land-cloud-measure-stops-early

## Setup warnings
none

- Branch: land-cloud-measure-stops-early 331ae20 "test: cloud areas of measure-stops-early"; first parent 8b45a0d; main 00c6397
- Areas: cloud-areas line present (17 areas run, not the whole suite)
- Areas asked: certificates checker_proof direct_run_proof_steps language_proof law_runs laws_page laws_wanted proof_page proof_refusals_wanted proof_wanted samples soundness subtype_laws theory_proof_steps theory_recursors_wanted theory_verify theory_verify_wanted 
- Areas run: all 17 (every asked test file has a result file); samples folder present
- Baseline: 7293cbc, 3 hours old (full suite 6429 ✓, 288 ✗ in 501 tests)
- This run: wax tests: 440 ✓, 37 ✗, 3 ⊘ skipped in 17 tests, 4724 s; failed: test_proof_wanted.wax wax/test_proof_refusals_wan
- NEWLY FAILING: none (all 37 red test names are in the baseline)
- NEW lines: 0
- NEWLY PASSING: 2 reported as 'fixed, green now' (test/wax/run.sh --known records them in test/reds.txt): wax/test_proof_refusals_wanted.wax: an axiom is reported; wax/test_theory_verify.wax: a proposition implies itself by the function giving its proof
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-0799ef96a1960522, 7.3M)
- Setup 39 s; run 78 min (long lean/verify jobs held the slots; job-slot waited 600 s)
