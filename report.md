# Cloud landing suite: land-cloud-proof-base

## Setup warnings
none

- Branch: land-cloud-proof-base, 26e10e9 "refactor: the proof's shared base serves a program followed to a depth as well as the whole one"
- First parent: c5d42a6; main: 4bc47b4
- Areas: from the commit's `cloud-areas:` line. Areas asked: language_proof theory. Areas run: language_proof (test_language_proof.sh) and all test_theory*.wax (28 files) + hello. Nothing NOT RUN, nothing INCOMPLETE.
- Baseline: 9a34e26, 76 minutes old: "6057 ✓, 338 ✗, 20 ⊘ in 487 tests"
- This run: wax tests: 546 ✓, 118 ✗, 0 ⊘ skipped in 29 tests, 2808 s
- NEWLY FAILING (1; the run itself also flags it as "red and not in test/reds.txt"):
  ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 98 unasked, 653 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
  (wax/test_theory_arithmetic.wax; a certificates line is printed before the expected output)
- NEW lines (test file absent from baseline): none found
- NEWLY PASSING: 3 (the other 117 reds were red in the baseline too):
  a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other
- Native wax built: yes (hello green, 13 ✓ in 9 s). Compiler packed: yes (wax1-e96948e9550a252d, 5.0M)
- Setup: ~ see toolchain run (ok); run: 47 minutes
