# Cloud landing suite: land-cloud-format-not-stable-1

## Setup warnings
none

- Branch: land-cloud-format-not-stable-1, d4552eb "fix: formatting a formatted file changes nothing"; first parent 88a97ba; main 88a97ba
- Areas: whole suite (no cloud-areas line). Areas asked: none. Areas run: all. Samples ran.
- Baseline: 6e73e9a (3 hours ago) chore: wax full suite
  - base: wax tests: 6144 ✓, 320 ✗, 21 ⊘ skipped in 493 tests, 8
  - new:  wax tests: 6177 ✓, 327 ✗, 22 ⊘ skipped in 494 tests, 7
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (5.4M). Setup 28 s; run about 118 min (7048 s of test time).

## NEWLY FAILING (8, by test name)
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 457 hit, 127 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question
✗ wax verify: a law with its proof is Proved: got "certificates: 458 hit, 167 unasked, 0 kernel changed, 1 axiom gone, 2 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: a law nobody proved is Tested: got "certificates: 586 hit, 209 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 493 hit, 201 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: a law over nat is proved by induction: got "certificates: 494 hit, 224 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ refl proves what computes to the same: got "certificates: 476 hit, 168 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 493 hit, 205 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

All 8 show an extra first line "certificates: N hit, M unasked, 0 kernel changed, 1 axiom gone, … type changed, …" in the output of wax verify, before the expected verdict. Looks like a certificate-statistics line leaking into verify output (stdout/stderr merged in the cloud?); likely not the format fix itself, but not checked on main.

## NEW lines (file not in baseline): none identified
## NEWLY PASSING (1)
✗ test_dev.wax compiled and ran  (test_dev.wax; the baseline red line is gone)
