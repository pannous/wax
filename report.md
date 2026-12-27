# Cloud landing suite: land-cloud-joined-twentyfour

## Setup warnings
none

- Branch: land-cloud-joined-twentyfour, 2b9da20, "test: whole suite of the batch and own-name-before-operator on the new seed"
- First parent: 566be15; main: 67aa4c4
- Areas: whole suite (no cloud-areas line). Areas asked: none. Areas run: all. Samples folder present.
- Baseline: 505f0d9, 5 hours old (full-suite results)
- This run: wax tests: 6292 ✓, 310 ✗, 23 ⊘ skipped in 499 tests, 1
- Baseline: wax tests: 6220 ✓, 320 ✗, 22 ⊘ skipped in 497 tests, 7
- Native wax built: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes (wax1-4617820456293f0e, build.tar.xz 5.7M)
- Setup: 42 s; run: ~245 min (14729 s)

## NEWLY FAILING (0 existing tests; 1 new-file line)
✗ test_site.wax compiled and ran
(test_site.wax is not in the baseline: NEW, 1 line, wax/test_site.wax: "test_site.wax compiled and ran")

## NEWLY PASSING: 11
✗ a bound no hypothesis gives is not Proved
✗ a parameter that stays meets a result that is a function
✗ refl proves what computes to the same
✗ the type of i names the argument before it
✗ wax --sandbox refuses a process
✗ wax verify gives each axiom and law its verdict, from any folder
✗ wax verify: a broken law shows its counterexample
✗ wax verify: a law nobody proved is Tested
✗ wax verify: a law over nat is proved by induction
✗ wax verify: a law with its proof is Proved
✗ wax verify: an unproven law shows as Unproven
