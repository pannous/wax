# Cloud landing suite: land-cloud-literals-door-3

## Setup warnings
none

- Branch: land-cloud-literals-door-3, 50da7788, "test: the cloud's run of literals-door-3"
- First parent: 3f8f8865; main: 002dd520
- Areas: from the commit (`cloud-areas: kernel_mutants hello theory proof check`), not the whole suite
- Areas asked: kernel_mutants hello theory proof check; Areas run: the same (35 test files ran)
- Baseline: 705ee453 (42 seconds old at fetch) full suite 6877 ✓, 272 ✗, 23 ⊘ in 508 tests
- This run: wax tests: 764 ✓, 131 ✗, 0 ⊘ skipped in 35 tests, 3049 s
- Native wax built: yes (tree's wax1-2149322bccfd1502); compiler packed: yes (8.0M)
- Setup 31 s (toolchain); run about 51 min

## NEWLY FAILING (6), all one cause: `wax verify` prints an extra first line "certificates: 0 hit, N unasked, M kernel changed, …" before the result
- ✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 151 unasked, 546 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
- ✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 184 unasked, 700 kernel changed, …\ntested: Tested", expected "tested: Tested"
- ✗ wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 200 unasked, 634 kernel changed, …\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
- ✗ wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 201 unasked, 634 kernel changed, …\nhard: Unproven", expected "hard: Unproven"
- ✗ wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 219 unasked, 646 kernel changed, …\ndoubled: Proved", expected "doubled: Proved"
- ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 206 unasked, 638 kernel changed, …\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
(first five in wax/test_proof_refusals_wanted.wax, last in wax/test_theory_arithmetic.wax)

NEW lines (file absent from baseline): none.
Newly passing: 3 (a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other)
Note: the run's own reds file also lists "Exists eliminates into Prop only: its witness stays inside proofs" as fixed, green now.
