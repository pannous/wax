# Cloud landing suite: land-cloud-stack-tip-1230b

## Setup warnings
none

- Branch: land-cloud-stack-tip-1230b e22817b — fix: the installed wax names the commit and time its compiler was built
- First parent: f7ae868; main: 0834086
- Areas: whole suite (no cloud-areas line)
- Baseline: e135642, 62 minutes old (at fire time): wax tests: 6709 ✓, 273 ✗, 23 ⊘ skipped in 504 tests, 9938 s; failed: test_R_wanted.wax test_agnostic_wan
- This run: wax tests: 6716 ✓, 285 ✗, 23 ⊘ skipped in 504 tests, 13058 s; failed: test_R_wanted.wax test_agnostic_wa
- Native wax built: yes (hello 13 ✓); compiler packed: yes (wax1-536e0ce0d37f6221, /tmp/build.tar.xz 7.7M)
- Setup 36 s; run 13058 s (~218 min)
- Samples folder present; test_samples ran.
- Newly passing: 0
- NEW (test file absent from baseline): 0

## Newly failing (12, by name; all in the certificate/verify tests)
Pattern: expected output now gets an extra first line `certificates: 0 hit, N unasked, M kernel changed, ...` before the verdict (e.g. got "certificates: 0 hit, 82 unasked, 612 kernel changed, ...\ndouble_even: Proved", expected "double_even: Proved").
✗ a bound no hypothesis gives is not Proved
✗ a law by a law of an earlier run turns no certificate down in the next
✗ a proof by a module's axioms turns no certificate down in the next run
✗ a second wax verify of a law found by searching turns no certificate down
✗ a standalone wax runs a program and verifies a file with no seed folder beside it
✗ refl proves what computes to the same
✗ wax verify gives each axiom and law its verdict, from any folder
✗ wax verify: a broken law shows its counterexample
✗ wax verify: a law nobody proved is Tested
✗ wax verify: a law over nat is proved by induction
✗ wax verify: a law with its proof is Proved
✗ wax verify: an unproven law shows as Unproven
