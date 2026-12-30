# Cloud landing suite: land-cloud-thirtyfourth-names

## Setup warnings
none

- Branch: land-cloud-thirtyfourth-names, 41bee3b "test: the joined stack with functions passed by name"; first parent 1eb6922; main at 8e783c6-era (origin/main fetched at run time)
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: certificates checker_proof functions_calls hello lambda_page language_proof packages rules samples
- Areas run: the same nine (10 tests ran; samples ran, samples folder present)
- Baseline: 8e783c6, 39 minutes old at fetch (full suite: 6697 ✓, 284 ✗ in 504 tests)
- This run: wax tests: 292 ✓, 3 ✗, 3 ⊘ skipped in 10 tests, 6117 s
- Native wax built; hello green (13 ✓); compiler packed (build.tar.xz, 7.7M)
- Setup 36 s; run about 102 minutes

## NEWLY FAILING (1)
✗ a law by a law of an earlier run turns no certificate down in the next: got certificates: 670 hit, 26 unasked, 4 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question

## Red but already red in baseline (2), wax/test_certificates.sh
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 104 unasked, 645 kernel changed ...
✗ a proof by a module's axioms turns no certificate down in the next run: got 2

The run's own "regressions, red and not in test/reds.txt" list names all three certificate tests.
Slot wait: job-slot.sh waited 600 s on a verify.wasm and a lean job (the run was slow, not stuck).

## NEW lines: 0. NEWLY PASSING: 0 found by name.
