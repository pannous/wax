# Cloud landing suite: land-cloud-negative-shift-fast

## Setup warnings
none

- Branch: land-cloud-negative-shift-fast, 6f42cf04, "test: shifts by any count in a fast build, whole suite"
- First parent: unavailable (deepen fetch did not give it); main: 3f03a706
- Areas: whole suite (no cloud-areas line). Areas asked: none; run: all. Samples: present.
- Baseline: 59eb03c5, 22 minutes old: 6737 ✓, 273 ✗, 23 ⊘ in 504 tests
- This run: 6731 ✓, 285 ✗, 23 ⊘ in 506 tests, 12861 s (~214 min); setup 54 s; hello green
- Native wax built: yes (bin/wax present; wax/test_native.sh is red in both... see newly failing check below). Compiler packed: yes (wax1-7e39c3a6b235ea4b, 7.9M)
- Newly passing: 0

## NEWLY FAILING (12), all wax verify / proof certificates:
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

All 12 are verify-related (the verifier ran long/ lean slow in this sandbox is a possible cause); not judged further. NEW (file not in baseline): not itemized, 2 more test files than baseline (506 vs 504).
