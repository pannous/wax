# Cloud landing suite: land-cloud-seventh

## Setup warnings
none

Branch: land-cloud-seventh, a0269f6 "test: map with a function that gives nothing, the laws of json and yaml"; first parent 59896e0; main 19d68bc.
Areas: from the commit (`cloud-areas:` line).
Areas asked: check direct_run_proof_steps dynamic functions functions_calls hello json lambda_page law_runs laws_page library native rules samples theory_verify yaml
Areas run: all of them (result files for each present; none under NOT RUN). Samples folder was present.
Baseline: e5305cb, 2 hours old: 6539 ✓, 287 ✗, 23 ⊘ in 502 tests (whole suite).
This run: wax tests: 1234 ✓, 22 ✗, 6 ⊘ skipped in 27 tests, 3663 s; failed: test_functions_wanted.wax, wax/test_theory_verify.wax, wax/test_theory_verify_wanted.wax
NEWLY FAILING: none (all 22 red names are also red in the baseline).
NEW lines: none.
NEWLY PASSING: 1 per run output ("wax/test_theory_verify.wax: a proposition implies itself by the function giving its proof", fixed, green now). The unrestricted comm count is not meaningful for an areas run.
Native wax built: hello green, no build errors noted.
Compiler packed: yes (wax1-5ae5592c8057bf95, 7.8M).
Setup: 40 s. Run: ~61 min.
