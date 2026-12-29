# Cloud landing suite: land-cloud-nineteenth

## Setup warnings
none

- Branch: land-cloud-nineteenth, 391c2855, "test: block-denotes on the second batch"; first parent f5bd14eb; main 4fad6394
- Areas: from the commit (`cloud-areas:` line), 15 areas. Areas asked: type_page law_runs certificates effects equality_page equality_wanted types types_letter reflection_page native samples dynamic direct_run_proof_steps check. All ran (20 test files, none NOT RUN); samples present and run (test_samples.sh green).
- Baseline: 7c8ef601 (72 minutes old), full suite 6620 ✓, 281 ✗ in 502 tests
- This run: wax tests: 776 ✓, 23 ✗, 6 ⊘ skipped in 20 tests, 4416 s
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-06a0be58..., 7.9M)
- Setup: 47 s; run: about 74 minutes

## NEWLY FAILING (3, all in the red-not-in-reds.txt regression list)
- ✗ a proof by a module's axioms turns no certificate down in the next run: got 2 (wax/test_certificates.sh)
- ✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 186 unasked, 563 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question (wax/test_certificates.sh)
- ✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 116 unasked, 520 kernel changed, ... (wax/test_native.sh)
(Likely cause: certificate cache never hits on a fresh cloud box, "kernel changed" for all; unverified.)

NEW lines (file not in baseline): none identified.
Newly passing: not meaningful for an areas run (baseline holds the whole suite); the other 20 red lines are all red in the baseline.
