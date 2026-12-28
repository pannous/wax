# Landing suite: land-cloud-kernel-bundle

## Setup warnings
none

- Branch: land-cloud-kernel-bundle 573e354 "test: a test may name the time it takes, and the checker's proof reads one large Lean module beside one other"; first parent ad7e539; main 6899916
- Areas: from the commit's cloud-areas line (hello checker_proof language_proof own_promise text_row rules theory* functions_calls direct_run_proof_steps samples). Note: run.sh does not expand "theory*", so I passed the 28 theory_* test names by hand. Areas asked = areas run; none missing.
- Baseline: 6899916 (10 hours ago), full suite "6281 ✓, 310 ✗, 23 ⊘ in 500 tests"; its census failed (not relevant here)
- This run: wax tests: 740 ✓, 121 ✗, 3 ⊘ skipped in 37 tests, 5262 s
- Hello: green (13 ✓). Native wax built: yes (no build error). Compiler packed: yes (7.1M, pushed in results). Setup: 30 s. Run: ~88 min.
- SAMPLES: ran (samples folder present, test_samples.sh 0 ✗).

## NEWLY FAILING (3, vs baseline by test name)
1. ✗ test_checker_proof.sh exited 137 / ran to its end: guarded.sh killed a runaway at 9.0 GB past the 9 GB cap (lean -R . -o checker_constants.olean checker_constants.lean was 6.7 GB), after 38 minutes. The checker proof stopped; this is the change the commit targets, so the cloud box memory cap is hit.
2. ✗ test_language_proof.sh exited 137 / ran to its end: stopped after 9 minutes, guarded.sh killed a runaway: 9.1 GB past the 9 GB cap (lean -R . -o shared.olean shared.lean, 5.1 GB). It is in the baseline as red too, with a different text.
3. ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 160 unasked, 592 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

Others of the 121 reds are in the baseline (not new). NEW lines of files absent in the baseline: none found by name.
## NEWLY PASSING: 190 by name (mostly baseline reds of files not run here, counted wrongly: the baseline holds reds of tests not in this run, so this count is not meaningful for an areas run).
## NOT RUN: none
