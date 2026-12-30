# Landing suite: land-cloud-stack-tip-1230c

## Setup warnings
none

- Branch: land-cloud-stack-tip-1230c, ab95f54, "fix: wax deploy tells the login's window the program's address, or why there is none"
- First parent: 00b75da (this was reported by the clone's `HEAD^1`; the deepen fetch printed nothing). main: 0834086 at the start of the run, e135642 at the end.
- Areas: whole suite (the commit has no `cloud-areas:` line). Areas asked: none. Areas run: all, 504 tests. Samples folder present (43 entries).
- Baseline: e135642, 28 minutes old, "wax tests: 6709 ✓, 273 ✗, 23 ⊘ skipped in 504 tests, 9938 s; failed: test_"
- This run: wax tests: 6717 ✓, 285 ✗, 23 ⊘ skipped in 504 tests, 9796 s; failed: test_
- NEWLY FAILING: 12, all in the theory/verify area, apparently from stderr noise. Each got an added "certificates: N hit, N unasked, N kernel changed, ..." line before the expected output (or a changed count).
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
  (full got/expected text in /tmp/n.txt; the "certificates:" line appears as extra output in the failing tests)
- NEW lines (test files the baseline lacks): 0
- NEWLY PASSING: 0
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-243fd4b428405d6a, 7.7M)
- Setup: 27 s. Run: about 163 min (9796 s). test_checker_proof sat in lean for about 55 min before it was killed; test_theory_verify ran long too.
