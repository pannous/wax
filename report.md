# Cloud landing suite: land-cloud-stack-tip-1230f

## Setup warnings
none

- Branch: land-cloud-stack-tip-1230f, 26442ba "fix: translations take plain messages, plural ones only, and languages that lack some messages"
- First parent: 2333cf4; main: 8e783c6
- Areas: whole suite (no cloud-areas line). Areas asked: (none); areas run: all. Samples folder present.
- Baseline: e135642, 2 hours old: wax tests: 6709 ✓, 273 ✗, 23 ⊘ skipped in 504 tests, 9
- This run: wax tests: 6725 ✓, 285 ✗, 23 ⊘ skipped in 504 tests, 1, 11927 s (~199 min)
- Native wax: built (hello green, 13 ✓). Compiler packed: yes (/tmp/build.tar.xz, 11M).
- Setup: ~ few minutes (toolchain script rc 0)

## NEWLY FAILING (12 by name; all in test_certificates.sh / test_native.sh, which the baseline's failed list does not hold)
- ✗ a bound no hypothesis gives is not Proved
- ✗ a law by a law of an earlier run turns no certificate down in the next
- ✗ a proof by a module's axioms turns no certificate down in the next run
- ✗ a second wax verify of a law found by searching turns no certificate down
- ✗ a standalone wax runs a program and verifies a file with no seed folder beside it
- ✗ refl proves what computes to the same
- ✗ wax verify gives each axiom and law its verdict, from any folder
- ✗ wax verify: a broken law shows its counterexample
- ✗ wax verify: a law nobody proved is Tested
- ✗ wax verify: a law over nat is proved by induction
- ✗ wax verify: a law with its proof is Proved
- ✗ wax verify: an unproven law shows as Unproven

Verbatim got-lines of those files:
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 100 unasked, 649 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a law by a law of an earlier run turns no certificate down in the next: got certificates: 670 hit, 26 unasked, 4 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 32 unasked, 604 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a standalone wax runs a program and verifies a file with no seed folder beside it: got Hello

NEW (file absent from baseline) lines: 0 beyond the above; the failing files wax/test_certificates.sh (3 red) and wax/test_native.sh (2 red) are new reds vs baseline's failed list.
NEWLY PASSING: 0
