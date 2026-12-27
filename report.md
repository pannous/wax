# Cloud landing suite: land-cloud-joined-fourteen

## Setup warnings
none

- Branch: land-cloud-joined-fourteen 0c355f7 "chore: cloud run of the next batch with generic-condition"; first parent f1d5b35; main 88a97ba
- Areas: from commit (cloud-areas line). Areas asked: called_member check conditions_forms conditions_truthiness direct_run_proof_steps dynamic functions_calls generic_fields hello polymorphism_page rules samples subtype_page theory types . Areas run: all 15 have result files (48 test files ran). Complete.
- Baseline: 6e73e9a, 2 hours old: 6144 ✓, 320 ✗, 21 ⊘ in 493 tests (whole suite, not comparable in size)
- This run: 1146 ✓, 118 ✗, 3 ⊘ skipped in 48 tests, 2050 s (34 min)
- NEWLY FAILING (1): ✗ a bound no hypothesis gives is not Proved (wax/test_theory_arithmetic.wax): got "certificates: 0 hit, 207 unasked, 545 kernel changed, 0 axiom gone, ... unbounded: FAILED, counterexample a = 1, b = 0" — baseline green; run.sh lists it as a regression not in test/reds.txt
- Fixed, green now: wax/test_theory_elaborate.wax "a law computes through functions calling each other, reached through a third"
- All other 117 red lines also red in baseline (theory*/ *_wanted etc.). NEW lines: none. Newly passing by name: 201 raw, mostly baseline files not run here; only the elaborate test above is confirmed.
- Native wax built: hello green with tree's wax; compiler packed: yes (wax1-6a6ac3a236d33fbb, 5.6M); setup 29 s; hello 6 s
