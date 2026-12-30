# Landing suite: land-cloud-axioms-global-name

## Setup warnings
none

- Branch: land-cloud-axioms-global-name, 155eca25, "test: the global's name with the proofs"
- First parent: a1cafeb7; main: 0e0eba41
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: certificates checker_proof direct_run_proof_steps dynamic language_proof law_runs samples
- Areas run: the same seven (all have result files; NOT RUN: none)
- Baseline: 988b4ea5 (5 hours old) "fix: a function's constant whose function is not compiled right..."; its summary: wax tests: 6620 ✓, 281 ✗, 23 ⊘ in 502 tests, 9801 s (whole suite, only the files that ran compared)
- This run: wax tests: 211 ✓, 2 ✗, 3 ⊘ skipped in 8 tests, 5813 s; failed: wax/test_certificates.sh

## NEWLY FAILING (2, both in wax/test_certificates.sh, passing in the baseline)
- ✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 597 hit, 94 unasked, 0 kernel changed, 2 axiom gone, 0 type changed, 0 value changed, 0 other question ... (expected: no certificate turned down, per the test)
- ✗ a proof by a module's axioms turns no certificate down in the next run: got 2 / 1, expected 1 / 1

Looks like the branch's change of the global's name leaves "2 axiom gone" in the certificates of the next run.

NEW lines: none. NEWLY PASSING: 0.
Skipped (⊘, environment): gpu_f16, meshlet_grid (no libwgpu_native), sound_kick_samples (no SDL3).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-fded6992453be1e3, 7.9M).
Setup: 103 s. Run: ~97 min.
