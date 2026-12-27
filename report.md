# Cloud landing suite: land-cloud-after-freeze

## Setup warnings
none

- Branch: land-cloud-after-freeze, e134d7c, "chore: cloud run of after-freeze"; first parent e942f7d; origin/main 1bf7477
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all. Samples folder present.
- Baseline: eb364f8 (14 min old at fetch) — 6342 ✓, 302 ✗ in 500 tests, 10006 s
- This run: 6345 ✓, 313 ✗, 23 ⊘ in 500 tests, 9500 s (~158 min)
- Native wax: hello green with the tree's compiler (wax1-d423b234727c697e); no build.log errors seen
- Compiler packed: yes, /tmp/build.tar.xz (6.8M)
- Setup: 28 s

## Newly failing (11, by test name)
- law double_even(n: nat): Even(double(n)) :=: got line 9:24: this gives Even(0), the function says it gives Even(double(n)): a build reads no body of double, wax verify does…, expected it compiles
- wax verify: a law with its proof is Proved / a law nobody proved is Tested / a broken law shows its counterexample / an unproven law shows as Unproven / a law over nat is proved by induction: the output has an extra first line "certificates: 0 hit, N unasked, ~550 kernel changed, …" before the verdict
- wax verify gives each axiom and law its verdict, from any folder (same extra line)
- a second wax verify of a law found by searching turns no certificate down (0 hit, 153 unasked, 593 kernel changed)
- a proof by a module's axioms turns no certificate down in the next run: got 2
- a standalone wax runs a program and verifies a file with no seed folder beside it: got Hello
- a bound no hypothesis gives is not Proved
- refl proves what computes to the same
(Several are likely cold certificate caches in a fresh sandbox, not regressions.)

Newly passing: 0. NEW lines (test files absent from the baseline): none found.
test_certificates.sh and test_native.sh failed (guarded run killed once, no result .txt files).
