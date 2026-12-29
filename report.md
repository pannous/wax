# Cloud landing suite: land-cloud-wrong-proof-in-function

## Setup warnings
none

- Branch: land-cloud-wrong-proof-in-function, 1b9e34f, "test: a proof of another value is refused in a body, a result and a statement, and in a function nothing calls"
- First parent: fbf7270; origin/main: ee3091e
- Areas: whole suite (no cloud-areas line). Areas asked: (none); areas run: all.
- Baseline: ee3091e (13 minutes old at fetch), "wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests"
- This run: wax tests: 6449 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11055 s
- NEWLY FAILING: 0
- NEW lines (test file not in baseline): 0
- NEWLY PASSING: 0 by test name (5 ✓ more overall: baseline's 6444 vs 6449)
- Red outside test/reds.txt (also in baseline): wax/test_guardrails.wax: emit-infers-type
- Reported fixed/green now: test_subtype_wanted (type of i names the argument), wax/test_playground.sh (page loads), test_proof_refusals_wanted (an axiom is reported), test_theory (axioms a law rests on), test_theory_verify (proposition implies itself)
- NOT RUN (no result; the network is blocked in the sandbox): test_earthquakes_wanted, test_polymarket, test_wikipedia, test_world, test_world_alone, test_world_wanted, wax/test_javascript.sh
- Two tests were killed by guarded.sh caps (test/wax/run.sh line 307)
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (wax1-8bd49adf9558210c, 7.2M)
- Setup: 37 s; run: ~184 minutes (11055 s)
- Samples folder present.
