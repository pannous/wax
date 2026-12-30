# Landing suite: land-cloud-thirtyeighth-next

## Setup warnings
none

- Branch: land-cloud-thirtyeighth-next, 13ad15d "test: the next stack, ten branches of 30 Dec"; first parent 0616a22; main 26442ba
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: complex conversion debug direct_run_proof_steps encoding enum events exact fractions functions hello keys law_runs laws_page markup matrix modules native numbers overloading rules samples theory 
- Areas run: all asked (64 test files ran, each has a result file)
- Baseline: e135642, 55 minutes old (full suite): 6709 ✓, 273 ✗ in 504 tests
- This run: 1725 ✓, 124 ✗, 6 ⊘ in 64 tests, 4146 s
- NEWLY FAILING (3), all from the same cause (every verify call prints an extra "certificates: 0 hit, N unasked, ~600 kernel changed…" line):
  - ✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 32 unasked, 604 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
  - ✗ a standalone wax runs a program and verifies a file with no seed folder beside it: got Hello
  - ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 104 unasked, 651 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
- NEW lines (test file not in baseline): none identified (the baseline holds no per-file lines)
- NEWLY PASSING: 3 (a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-e0169493eec8add0, 7.7M)
- Setup: 33 s; run: ~69 min
- Most other reds (the *_wanted, theory_*) are old reds, also red in the baseline.
