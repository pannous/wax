# Cloud landing suite: land-cloud-lambda-proofs

## Setup warnings
none

- Branch: land-cloud-lambda-proofs, 9e0dba15, "test: the whole suite over lambda-proofs"; first parent: none (root commit in the shallow clone); main: 1fb6bb9 (at start)
- Areas: whole suite (no cloud-areas line). Areas asked: none. Areas run: all.
- Baseline: main test/results.txt, 505f0d9 (32 seconds old when read)
- This run: wax tests: 6230 ✓, 312 ✗, 22 ⊘ skipped in 497 tests, 9205 s
- Baseline:  wax tests: 6220 ✓, 320 ✗, 22 ⊘ skipped in 497 tests, 7187 s
- NEWLY FAILING: none (0)
- NEW lines (test file absent from baseline): 0
- NEWLY PASSING: 8
  - ✗ a bound no hypothesis gives is not Proved
  - ✗ refl proves what computes to the same
  - ✗ wax verify gives each axiom and law its verdict, from any folder
  - ✗ wax verify: a broken law shows its counterexample
  - ✗ wax verify: a law nobody proved is Tested
  - ✗ wax verify: a law over nat is proved by induction
  - ✗ wax verify: a law with its proof is Proved
  - ✗ wax verify: an unproven law shows as Unproven
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-fd27ae5330b5eb4a, 5.7M).
- Setup: 30 s. Run: ~153 min (9205 s).
- Notes: two tests were killed by guarded.sh caps (red, run went on); lean job-slot waits of 647 s occurred.
