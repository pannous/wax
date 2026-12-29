# Cloud landing suite: land-cloud-shorter-reading-chain-stack

## Setup warnings
none

- Branch: land-cloud-shorter-reading-chain-stack 6af89da test: shorter-reading-chain on the release stack in the cloud; first parent ce970ee; main bad3e8e
- Note: the push-triggered branch land-cloud-module-named-in-clash was already claimed by a parallel run; this run took this branch instead.
- Areas: from the commit's cloud-areas line (not the whole suite)
Areas asked: as_page call_page conversion direct_run_proof_steps format functions functions_calls functions_returns hello laws number_page operators overloading possessive precedence rules samples theory_elaborate 
Areas run: all 18 asked areas have result files (as test_<a>.wax, _page/_wanted variants or test_<a>.sh); none missing
- Baseline: bad3e8e (2 hours old): wax tests: 6438 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, 1 (whole suite, not comparable in size)
- This run: wax tests: 705 ✓, 48 ✗, 3 ⊘ skipped in 30 tests, 2080 s; failed: test_functions_want
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (wax1-ab360b219cfd8edb, 7.6M)
- Run: ~35 min (2080 s)

## NEWLY FAILING (1)
✗ wax/test_functions.wax: a function that gives nothing is no map's, at the user's line  (also listed by the run as a regression: red and not in test/reds.txt)

NEW lines (test files absent from baseline): none found
Newly passing: not computed meaningfully (baseline spans the whole suite, 239 whole-baseline reds are simply not in this areas run)
