# Cloud landing suite: land-cloud-stack-tip-1230

## Setup warnings
none

- Branch: land-cloud-stack-tip-1230, f7ae868, "docs: kmeans labels its clusters from 0, as its lists index them"
- First parent: 35c04a0; origin/main: 0834086
- Areas: whole suite (no cloud-areas line). Areas asked: (none); areas run: all 504 tests. Samples folder present.
- Baseline: e135642 (2 hours ago) `wax tests: 6709 ✓, 273 ✗, 23 ⊘ skipped in 504 tests, 9`
- This run: `wax tests: 6716 ✓, 285 ✗, 23 ⊘ skipped in 504 tests, 1` (one test killed by the 7200 s cap: line 307 "Killed")
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (build.tar.xz, 7.7M).
- Setup: 31 s; run: 256 min (15373 s, long: lean/checker_proof, certificates 2998 s, native 1379 s).

## NEWLY FAILING (12, 0 newly passing, 0 NEW-file lines)
Almost all are one cause: the verify output now carries an extra first line `certificates: 0 hit, N unasked, ~600 kernel changed, ...` before the verdict (cold certificate cache in the sandbox), so the expected text no longer matches. Others are certificate cache hit-count checks (e.g. "670 hit, 26 unasked, 4 kernel changed").
- ✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 104 unasked, 645 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
- ✗ a law by a law of an earlier run turns no certificate down in the next: got certificates: 670 hit, 26 unasked, 4 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
- ✗ a proof by a module's axioms turns no certificate down in the next run: got 2
- ✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 36 unasked, 600 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
- ✗ a standalone wax runs a program and verifies a file with no seed folder beside it: got Hello
- ✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 82 unasked, 612 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
- ✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 111 unasked, 773 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
- ✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 103 unasked, 646 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
- ✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 104 unasked, 646 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
- ✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 123 unasked, 654 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
- ✗ refl proves what computes to the same: got "certificates: 0 hit, 76 unasked, 616 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
- ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 108 unasked, 647 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
- also: "a standalone wax runs a program and verifies a file with no seed folder beside it" (got Hello)
