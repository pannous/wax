# Cloud landing suite: land-cloud-twentyfourth-whole

## Setup warnings
none

- Branch: land-cloud-twentyfourth-whole, 7b0cf24, "test: the whole suite on the next batch with simplify-ranges"
- First parent: 47627ea; main: 0e0eba4
- Areas asked: (none) — whole suite (no cloud-areas line). Areas run: whole suite, 504 tests.
- Baseline: ed7de67 (6 hours old) test/results.txt
- This run: wax tests: 6693 ✓, 286 ✗, 23 ⊘ skipped in 504 tests, 13546 s
- Baseline:  wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 9801 s
- Native wax built: yes (hello green; tree's compiler built). Compiler packed: yes (wax1-ae573fbfb35c269b, 7.9M).
- Setup: ~425 s incl. toolchain + hello; run: ~226 min (13546 s).
- Samples folder present.

## Newly failing (13, compared by test name)
All sit in the wax verify / certificates / checker-proof family. Most show the certificates summary line ("certificates: N hit, … 14 type changed …") printed before the expected output; test_certificates.sh was killed by guarded.sh after 3600 s (a runaway), likely the cause of the missing/extra lines.
- ✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:28:65: error: Tactic `decide` proved that the proposition, expected 
- ✗ a bound no hypothesis gives is not Proved: got "certificates: 527 hit, 173 unasked, 0 kernel changed, 0 axiom gone, 14 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
- ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
- ✗ a proof by a module's axioms turns no certificate down in the next run: got 2
- ✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 528 hit, 168 unasked, 0 kernel changed, 0 axiom gone, 13 type changed, 0 value changed, 0 other question
- ✗ refl proves what computes to the same: got "certificates: 508 hit, 138 unasked, 0 kernel changed, 0 axiom gone, 14 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
- ✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: grep -E ^r: |no module
- ✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 492 hit, 98 unasked, 0 kernel changed, 0 axiom gone, 14 type changed, 0 value changed, 0 other question
- ✗ wax verify: a broken law shows its counterexample: got "certificates: 527 hit, 169 unasked, 0 kernel changed, 0 axiom gone, 13 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
- ✗ wax verify: a law nobody proved is Tested: got "certificates: 617 hit, 178 unasked, 0 kernel changed, 0 axiom gone, 13 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
- ✗ wax verify: a law over nat is proved by induction: got "certificates: 531 hit, 192 unasked, 0 kernel changed, 0 axiom gone, 15 type changed, 2 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
- ✗ wax verify: a law with its proof is Proved: got "certificates: 495 hit, 150 unasked, 0 kernel changed, 0 axiom gone, 17 type changed, 2 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
- ✗ wax verify: an unproven law shows as Unproven: got "certificates: 527 hit, 168 unasked, 0 kernel changed, 0 axiom gone, 13 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"

## NEW lines (test file not in baseline): none identified by name comparison

## Newly passing: 8 (names absent from this run's reds)
- ✗ a declared index holds the value counted its way
- ✗ a dividend is its Euclidean quotient times the divisor plus its remainder
- ✗ a position meeting brackets is converted to an index
- ✗ a theorem is proved by the law its `by` names
- ✗ a theorem is proved by the laws `by` names in parentheses
- ✗ a theorem is proved by the laws its `by` names, one after the other
- ✗ arithmetic keeps a position a position
- ✗ the Euclidean remainder is never negative

## NOT RUN: none
