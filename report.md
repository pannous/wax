# Cloud landing suite: land-cloud-twentythird-parameters

## Setup warnings
none

- Branch: land-cloud-twentythird-parameters 935df411 "test: new type parameters on the second batch"; first parent c97b6001; main 0e0eba41
- Areas: cloud-areas line present (29 areas asked, 54 test files ran, a superset); Areas asked: /tmp/asked.txt copy, none missing from the ran files
- Baseline: 0a39d0be (4 hours old) "fix: % asks for the divisor's sign..."
- Summary: wax tests: 1668 ✓, 34 ✗, 3 ⊘ skipped in 54 tests, 5111 s
- NEWLY FAILING (2, both in wax/test_checker_proof.sh):
  - ✗ Lean takes every module about the checker, no theorem left open
  - ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
  (likely Lean memory/time on the 2-core sandbox; the run itself lists them as regressions not in test/reds.txt)
- NEW lines: 0
- Newly passing: count 247 is inflated (baseline holds the whole suite, this run only the areas); not listed
- Native wax built: yes (hello green); compiler packed: yes (wax1-dd7c933877ae78de)
- Setup 38 s, run 85 min
