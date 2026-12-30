# Cloud landing suite: land-cloud-stack-tip-1230e

## Setup warnings
none

- Branch: land-cloud-stack-tip-1230e 8984411, "fix: translations take plain messages, plural ones only, and languages that lack some messages"
- First parent f49a787; main 0834086
- Areas: whole suite (no cloud-areas line). Areas asked: (none); Areas run: all 504 tests
- Baseline: e135642 2 hours ago (hourly full suite)
- This run: wax tests: 6724 ✓, 286 ✗, 23 ⊘ skipped in 504 tests, 12986 s; fa
- Baseline: wax tests: 6709 ✓, 273 ✗, 23 ⊘ skipped in 504 tests, 9938 s; fai
- Native wax built / hello green (13 ✓); compiler packed: yes (build.tar.xz, 10M)
- Run: 12986 s (~216 min)
- Newly passing: 0

## Caveat
I killed one wax process (pid under test_certificates.sh) at ~2350 s of that test, thinking it hung; it was a fresh live process. That can account for part of the certificate reds below. Also 2 tests were Killed by the guard (whole-seconds cap).

## NEWLY FAILING (13)
✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 100 unasked, 649 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a law by a law of an earlier run turns no certificate down in the next: got certificates: 670 hit, 26 unasked, 4 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a proof by a module's axioms turns no certificate down in the next run: got 2
✗ a certificate one build signed is taken by another build of the same kernel: got r: Proved 0, wax: no module at /home/user/wax/data/wax-tests/certificates.2154/other.wasm 0, expected r: Proved 0, r: Proved 0
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 32 unasked, 604 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ a standalone wax runs a program and verifies a file with no seed folder beside it: got Hello
✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 78 unasked, 616 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 107 unasked, 777 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 99 unasked, 650 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 100 unasked, 650 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"
✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 119 unasked, 658 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ refl proves what computes to the same: got "certificates: 0 hit, 72 unasked, 620 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 104 unasked, 651 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"

Files: test_certificates.sh, test_native.sh, test_proof_refusals_wanted.wax, test_proposition_refusals_wanted.wax, test_theory_arithmetic.wax. Most are 'certificates: N hit/unasked/kernel changed' text prefixed to verify output (certificate stat line now printed).
NEW (file absent from baseline): none checked beyond the above
