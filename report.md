# Cloud landing suite: land-cloud-sums-atoms-once

## Setup warnings
none

Branch: land-cloud-sums-atoms-once d9f31534 refactor: the unknowns of a sum are collected in one place and put back in one place
First parent: 1858f4ff; main: 1858f4ff
Areas asked: hello theory proof_page laws_page certificates answers direct_run_proof_steps subtype_laws
Areas run: same (hello theory proof_page laws_page certificates answers direct_run_proof_steps subtype_laws); an areas run, not the whole suite
Baseline: 3813c600, 3 hours old (full suite)
Baseline summary: wax tests: 6663 ✓, 275 ✗, 23 ⊘ skipped in 503 tests, 1
This run: wax tests: 681 ✓, 112 ✗, 0 ⊘ skipped in 35 tests, 3425 s; failed

Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-69dcbaee7e0c0de6, 7.9M). Setup: 311 s incl. hello+pack; run 3425 s (~57 min).

## NEWLY FAILING (3, all in wax/test_certificates.sh)
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 182 unasked, 573 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 177 unasked, 572 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question

## NEW (file absent from baseline): none checked beyond the above
## NEWLY PASSING: not meaningful for an areas run (the baseline lists reds of files that did not run; 164 raw)
Red lines otherwise: 112 ✗ in wax/test_theory*.wax (+ certificates), same files as the baseline's reds.
