# Cloud landing suite: land-cloud-joined-seven

## Setup warnings
none

- Branch: land-cloud-joined-seven, 10af681, "all waiting branches on main: typing, decimals-cost, language-proof, cast, operator-result-as, any-member-shadowed"
- First parent: 60d2612; main: e601a58
- Areas: whole suite (no cloud-areas line). Areas asked: none. Areas run: all.
- Baseline: 46de255 (main test/results.txt, 3 min old at the time)
  - Baseline: wax tests: 6153 ✓, 319 ✗, 22 ⊘ in 493 tests, 9283 s
  - This run:  wax tests: 6147 ✓, 327 ✗, 22 ⊘ in 496 tests, 15585 s
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (/tmp/build.tar.xz, 7.4M). Setup 51 s. Run about 260 min (slow Linux box; one test killed by cap).
- Samples folder present.

## NEWLY FAILING (12)
✗ a bound no hypothesis gives is not Proved
✗ a standalone wax runs a program and verifies a file with no seed folder beside it
✗ refl proves what computes to the same
✗ test_language_proof.sh exited 137
✗ test_language_proof.sh ran to its end
✗ test_site.wax compiled and ran
✗ wax verify gives each axiom and law its verdict, from any folder
✗ wax verify: a broken law shows its counterexample
✗ wax verify: a law nobody proved is Tested
✗ wax verify: a law over nat is proved by induction
✗ wax verify: a law with its proof is Proved
✗ wax verify: an unproven law shows as Unproven
Notes: test_language_proof.sh was killed (exit 137, guard cap), which accounts for the wax verify / refl / bound lines. test_site.wax and the standalone-wax line are also new.

## NEW (test file absent from baseline)
none listed apart (test count 496 vs 493 in baseline).

## NEWLY PASSING (4)
✗ as! forces a value by the wanted type's lossy rule: an int wraps into a byte
✗ as! wraps 2^63 into an i64
✗ as! wraps an int into an i32: 2^31
✗ as! wraps an int into an i32: 2^40
(These are as! cast lines: the branch's cast work likely fixed them.)

## NOT RUN
none
