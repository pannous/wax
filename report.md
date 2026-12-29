# Landing suite: land-cloud-twelfth-whole

## Setup warnings
none

- Branch: land-cloud-twelfth-whole, 9687fb99, "test: the whole line with positions and facts carried once"
- First parent: not fetched (deepen failed); main: 4fad6394
- Areas: whole suite (no cloud-areas line); Areas asked: (none); Areas run: all. Samples ran (test_samples.sh.txt present).
- Baseline: 4fad6394 (2 hours old): 6597 ✓, 281 ✗, 23 ⊘ in 502 tests
- This run: wax tests: 6614 ✓, 286 ✗, 23 ⊘ skipped in 503 tests, 12915 s; fa
- Native wax built: hello green with the tree's compiler; compiler packed: yes (wax1-3241001a7e2cca3c, 7.9M)
- Setup 46 s, run 12915 s (215 min)
- Note: land-cloud-twelfth-proofs was already claimed by another run.

## NEWLY FAILING (13)
✗ a bound no hypothesis gives is not Proved
✗ a proof by a module's axioms turns no certificate down in the next run
✗ a second wax verify of a law found by searching turns no certificate down
✗ refl proves what computes to the same
✗ test_certificates.sh ran to its end
✗ test_checker_proof.sh exited 137
✗ test_checker_proof.sh ran to its end
✗ wax verify gives each axiom and law its verdict, from any folder
✗ wax verify: a broken law shows its counterexample
✗ wax verify: a law nobody proved is Tested
✗ wax verify: a law over nat is proved by induction
✗ wax verify: a law with its proof is Proved
✗ wax verify: an unproven law shows as Unproven

test_checker_proof.sh exited 137 (killed, likely memory/cap); the verify/certificate lines are probably its fallout.

## NEW lines (file not in baseline): none computed separately

## NEWLY PASSING (8)
✗ a declared index holds the value counted its way
✗ a dividend is its Euclidean quotient times the divisor plus its remainder
✗ a position meeting brackets is converted to an index
✗ a theorem is proved by the law its `by` names
✗ a theorem is proved by the laws `by` names in parentheses
✗ a theorem is proved by the laws its `by` names, one after the other
✗ arithmetic keeps a position a position
✗ the Euclidean remainder is never negative
