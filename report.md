# Cloud landing suite: land-cloud-literals-door-main

## Setup warnings
none

- Branch: land-cloud-literals-door-main, 9b6cdb38, "test: the cloud's run of literals-door-main"
- First parent: 43ad993b; main: 2b6acbd1
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: check checker_proof language_proof proof theory
- Areas run: the same (36 test files, all with results; none NOT RUN)
- Baseline: 1ed4849b (3 hours ago), full suite: 6855 ✓, 275 ✗ in 508 tests
- This run: wax tests: 800 ✓, 131 ✗, 0 ⊘ skipped in 35 tests, 7175 s
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (/tmp/build.tar.xz, 8.0M, wax1-806cf32760ef64fe)
- Run: about 120 minutes; setup+hello about 6 minutes
- Samples folder present.

## NEWLY FAILING (6; names in this run's ✗ lines absent from the baseline's ✗ lines; baseline lines carry no file names, so the match is by name over the whole baseline)
- ✗ a bound no hypothesis gives is not Proved   (wax/test_theory_arithmetic.wax)
- ✗ wax verify: a broken law shows its counterexample
- ✗ wax verify: a law nobody proved is Tested
- ✗ wax verify: a law over nat is proved by induction
- ✗ wax verify: a law with its proof is Proved
- ✗ wax verify: an unproven law shows as Unproven
(the last five are from wax/test_proof_refusals_wanted.wax)

## NEW lines (file absent from the baseline): none identified

## NEWLY PASSING: 3
- a position proved in range from the loop's bounds leaves no check
- a universe never holds itself
- levels do not include each other

Failing files: test_proof_wanted.wax, wax/test_proof_refusals_wanted.wax, 20 wax/test_theory*.wax files (131 ✗ in all; 125 also red in the baseline).
