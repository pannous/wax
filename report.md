# Cloud landing suite: land-cloud-joined-twentynine

## Setup warnings
none

- Branch: land-cloud-joined-twentynine, 5bcfa7d, "test: the batch of eight on the speed fix"; first parent 94895e9; main f386dc2
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: answers check direct_run_proof_steps dynamic events frames functions_calls guardrails hello keys keyword_wanted markup markup_wanted packages samples signals tasks use_wanted version 
- Areas run: all of them (every asked area has a result file, samples included: test_samples.sh ✓, no red). No NOT RUN.
- Baseline: 28cd9d7 (2 hours old) "wax full suite 6249 ✓, 311 ✗ in 497 tests"
- This run: wax tests: 477 ✓, 17 ✗, 3 ⊘ skipped in 24 tests, 3321 s; failed: test_keyword_wanted, test_markup_wanted, test_use_wanted, wax/test_guardrails
- Baseline: 6249 ✓, 311 ✗, 23 ⊘ skipped in 497 tests, 7329 s (whole suite)
- NEWLY FAILING: none (all 17 red lines are in files already red in the baseline, compared by test name)
- NEW lines: none
- NEWLY PASSING: not determined for an areas run (baseline holds the whole suite, so a name-wise count would include unrun files); no red of a ran file disappeared that I could verify
- Native wax built: yes (hello green, 13 ✓ in 11 s)
- Compiler packed: yes (wax1-16b154f3f108d835, 5.7M)
- Setup: 36 s; run: about 55 min
