# Cloud landing suite: land-cloud-sandbox-whole

## Setup warnings
none

- Branch: land-cloud-sandbox-whole, 469b509 "test: a header naming a file is refused by fetch, and by the C word under it"
- First parent: 1561f54; origin/main: 732703b
- Areas asked: (none) — whole suite. Areas run: whole suite (494 tests). Samples folder present.
- Baseline: 6e73e9a, 3 hours old (hourly full-suite run)
- This run: wax tests: 6179 ✓, 326 ✗, 22 ⊘ skipped in 494 tests, 8808 s; fai
- Baseline:  wax tests: 6144 ✓, 320 ✗, 21 ⊘ skipped in 493 tests, 8572 s
- Native wax built: not checked separately (hello green with the installed/tree wax). Compiler packed: yes (wax1-82047b4e10f583fe, 5.3M)
- Setup 50 s; run 147 min (restarted once after a worker restart; first attempt lost)

## NEWLY FAILING (8, all the same shape: verify prints an extra "certificates: … hit, … unasked, … 1 axiom gone, 3 type changed …" line before the expected output)
✗ a bound no hypothesis gives is not Proved: got "certificates: 493 hit, 205 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
✗ refl proves what computes to the same: got "certificates: 476 hit, 168 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 457 hit, 127 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question
✗ wax verify: a broken law shows its counterexample: got "certificates: 493 hit, 201 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: a law nobody proved is Tested: got "certificates: 586 hit, 209 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a law over nat is proved by induction: got "certificates: 494 hit, 224 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ wax verify: a law with its proof is Proved: got "certificates: 458 hit, 167 unasked, 0 kernel changed, 1 axiom gone, 2 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 493 hit, 200 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"

NEW (test file missing from baseline): not determined

## NEWLY PASSING (2)
✗ test_dev.wax compiled and ran
✗ wax --sandbox refuses a process
