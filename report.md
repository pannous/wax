# Cloud landing suite: land-cloud-text-count-stale

## Setup warnings
none

- Branch: land-cloud-text-count-stale 1e840213 test: a program cannot write into a text, the whole suite in the cloud
- First parent: 5d898a07; main: 33b82a72
- Areas asked: none (no cloud-areas line); Areas run: whole suite (505 test files, all with results)
- Baseline: main test/results.txt 1ed4849b (about 46 s old when read): 6855 ✓, 275 ✗ in 508 tests
- This run: wax tests: 6814 ✓, 283 ✗, 23 ⊘ skipped in 505 tests, 17080 s
- Native wax built: yes (hello 13 ✓ in 12 s); compiler packed: yes (wax1-6eec42bd, 8.0M)
- Setup ~6 min (toolchain+hello); run 285 min

## NEWLY FAILING (11, all from test/wax/test_certificates.sh; its got-text has an extra leading line 'certificates: N hit, ... ' before the expected output; the test was also killed by a guard once during the run, so likely environmental, unproven)
✗ a bound no hypothesis gives is not Proved
✗ a proof by a module's axioms turns no certificate down in the next run
✗ a second wax verify of a law found by searching turns no certificate down
✗ refl proves what computes to the same
✗ wax verify gives each axiom and law its verdict, from any folder
✗ wax verify leaves a program's on exit alone
✗ wax verify: a broken law shows its counterexample
✗ wax verify: a law nobody proved is Tested
✗ wax verify: a law over nat is proved by induction
✗ wax verify: a law with its proof is Proved
✗ wax verify: an unproven law shows as Unproven

## NEW (file not in baseline): 0 by key comparison

## NEWLY PASSING (3)
✗ a proposition with a witness stands beside a page's markup
✗ an enum whose case holds a proof of not p compiles
✗ an enum's parameter p is its own, not the p of a library
