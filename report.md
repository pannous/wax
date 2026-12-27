# Cloud landing suite: land-cloud-mutual-functions-law-1

## Setup warnings
none

- Branch: land-cloud-mutual-functions-law-1, c290f02, "fix: a law computes through functions that call each other"
- First parent: 12f98e3; origin/main: 12f98e3
- Areas: from the commit's `cloud-areas:` line (hello rules functions_calls samples direct_run_proof_steps laws_page laws_wanted proof_page proof_wanted check law_runs theory theory_* …). Areas asked = areas run (all 41 test files have result files; hello ran separately: 13 ✓). Samples folder present.
- Baseline: 6e73e9a (59 min old) "wax full suite 6144 ✓, 320 ✗ in 493 tests"
- This run: wax tests: 862 ✓, 133 ✗, 3 ⊘ skipped in 41 tests, 3578 s
- NEWLY FAILING (1):
  ✗ wax/test_theory_arithmetic.wax: a bound no hypothesis gives is not Proved: got "certificates: 493 hit, 207 unasked, 0 kernel changed, 1 axiom gone, 3 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
  (run.sh also listed it as "regression, red and not in test/reds.txt")
- NEW lines (test not in baseline): none
- Newly passing: 0
- Native wax built: yes (hello green, installed toolchain)
- Compiler packed: yes (/tmp/build.tar.xz, 5.3M, wax1-18afed73ea778012)
- Setup: 36 s; run: ~60 min
