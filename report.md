# Cloud landing suite: land-cloud-unknown-word-on-map

## Setup warnings
none

- Branch: land-cloud-unknown-word-on-map, 7ecf196, "chore: cloud run of unknown-word-on-map on main"; first parent 1b0a12d; main ee3091e
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: binding calls direct_run_proof_steps functions guardrails modules packages samples serve site subtype_wanted theory_elaborate types
- Areas run: all of them (every asked area has a result file); NOT RUN: none
- Baseline: ee3091e, 3 hours old: wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11403 s (full suite)
- This run: wax tests: 674 ✓, 53 ✗, 3 ⊘ skipped in 26 tests, 1750 s
- NEWLY FAILING: none (by test name vs baseline)
- NEW lines (files absent from baseline): none
- NEWLY PASSING: 0
- run.sh's own note: regression, red and not in test/reds.txt: wax/test_guardrails.wax: emit-infers-type (this red is also in the baseline, so not new). Fixed-and-green per run.sh: test_subtype_wanted.wax "the type of i names the argument before it" (listed in reds.txt, now green).
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-5b389333625e6c5e, 7.2M)
- Setup: 34 s; run: ~29 min
