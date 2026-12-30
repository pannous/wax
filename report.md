# Cloud landing suite: land-cloud-verify-used-rules

## Setup warnings
none

- Branch: land-cloud-verify-used-rules 03836118, subject: fix: wax verify takes a program that uses a rule of a file it uses, stored visits default 1
- First parent: c0af4027 (from the shallow deepen); origin/main: 1858f4ff
- Areas: whole suite (no cloud-areas line in the commit); Areas asked: (none); Areas run: all 504 tests
- Baseline: 3813c600 80 minutes ago (hourly full-suite results)
- Summary (this run): wax tests: 6694 ✓, 283 ✗, 23 ⊘ skipped in 504 tests, 10247 s
- Summary (baseline): wax tests: 6663 ✓, 275 ✗, 23 ⊘ skipped in 503 tests, 12937 s
- Native wax built: yes (tree's wax1 compiler built from the seed); compiler packed: yes (build.tar.xz, wax1-b481194de79fdd19)
- Setup: 35 s; run: ~171 min (10247 s; test_checker_proof.sh hit the guard's wall cap)
- Samples folder: present

## NEWLY FAILING (8, all a stray certificates line in wax verify output)
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 528 hit, 168 unasked, 0 kernel changed, 0 axiom gone, 13 type changed, 0 value changed, 0 other question
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 492 hit, 98 unasked, 0 kernel changed, 0 axiom gone, 14 type changed, 0 value changed, 0 other question
✗ wax verify: a law nobody proved is Tested: got "certificates: 617 hit, 178 unasked, 0 kernel changed, 0 axiom gone, 13 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 527 hit, 169 unasked, 0 kernel changed, 0 axiom gone, 13 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ refl proves what computes to the same: got "certificates: 508 hit, 138 unasked, 0 kernel changed, 0 axiom gone, 14 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 527 hit, 173 unasked, 0 kernel changed, 0 axiom gone, 14 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

Most show wax verify printing an extra first line 'certificates: N hit, M unasked, ... 13 type changed ...' that the tests do not expect (test_certificates.sh, test_native.sh, test_proposition_refusals_wanted, test_theory_arithmetic, test_theory_verify and others). 'a proof by a module's axioms turns no certificate down' got 2.

NEW lines (test files absent from baseline): 0 identified
NEWLY PASSING: 0
NOT RUN: none
