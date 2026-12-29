INCOMPLETE: verify (no test of verify exists; run.sh refuses the area, so it was left out)
# Cloud landing suite: land-cloud-unused-pure-value-2
## Setup warnings
none
Branch: land-cloud-unused-pure-value-2 9358e53 test: unused pure value on the new main; first parent a061812; main 449507e
Areas asked: hello effects theory mutability mutable_page variable signals signal samples direct_run_proof_steps rules functions functions_calls operators as_page loops check verify proof laws callbacks law_runs
Areas run: all asked except verify (cloud-areas line, not whole suite)
Baseline: a557f38 2 hours ago (full suite, so the comparison covers more tests than ran)
Run: wax tests: 1422 ✓, 157 ✗, 3 ⊘ skipped in 63 tests, 3643 s; failed: test_effects_wanted.wax test_functions_wanted.w
Baseline: wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 1
NEWLY FAILING (1):
✗ a function that gives nothing is no map's, at the user's line
  (wax/test_functions.wax, also listed by run.sh as red and not in test/reds.txt)
NEW lines: 0
Newly passing: ~131 by name, mostly tests whose files were not in this run; run.sh says fixed: test_proof_refusals_wanted 'an axiom is reported', test_theory 'the axioms a law rests on', test_theory_verify 'a proposition implies itself by the function giving its proof'
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-e23a9664ab64a8fc, 7.8M). Run: 3643 s (~61 min)
