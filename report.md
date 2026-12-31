# Cloud landing suite: land-cloud-sixtythird-tip

## Setup warnings
none

- Branch: land-cloud-sixtythird-tip 890dfd92 "test: areas for the cloud"; first parent 95021d8c; main 2c710b3c
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: direct_run_proof_steps drawing frames generic_fields hello library library_page lists modules native samples shaders signals storage wgsl
- Areas run: the same (21 test files, all have results)
- Baseline: 1ed4849b (2 hours old) full suite 6855 ✓, 275 ✗ in 508 tests
- This run: wax tests: 916 ✓, 3 ✗, 6 ⊘ skipped in 21 tests, 4610 s; failed: wax/test_modules.wax wax/test_native.sh

## Newly failing (2)
- ✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 486 hit, 104 unasked, 0 kernel changed, 0 axiom gone, 14 type changed, 0 value changed, 0 other question…
- ✗ wax verify leaves a program's on exit alone: got certificates: 688 hit, 280 unasked, 0 kernel changed, 0 axiom gone, 12 type changed, 0 value changed, 0 other question…
(both in wax/test_native.sh; both ✓ in the baseline: "type changed" certificates, 14 and 12)

Still red as in the baseline: wax/test_modules.wax "a compiled module and the program using it share the values of a file both use: got "0", expected "2"".
NEW lines: none. Newly passing: not counted (the baseline's reds of files not run are not comparable).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-3bef5d85dce5734d, 8.0M).
Setup: ~6 min (toolchain+hello, incl. fetch waits); run: 77 minutes.
