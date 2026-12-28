# Landing suite: land-cloud-by-library-laws

## Setup warnings
none

- Branch: land-cloud-by-library-laws fc8db6f "test: the library laws a by names"; first parent a04d2a6; main 4f16e54
- Areas asked (cloud-areas line in commit): hello theory_verify theory_verify_wanted certificates law_runs
- Areas run: the same 5 (areas run, not the whole suite)
- Baseline: d15daec, 29 minutes old (full suite 6429 ✓, 288 ✗)
- This run: wax tests: 326 ✓, 15 ✗, 0 ⊘ skipped in 5 tests, 2901 s
- NEWLY FAILING (vs baseline, by name):
  - wax/test_theory_verify.wax: ✗ by hands the statement to the provers with the laws it names
  (run.sh also lists it as "red and not in test/reds.txt")
- NEW lines: 0 (all 5 test files are in the baseline)
- Newly passing (run.sh "fixed, green now", 6): a dividend is its Euclidean quotient times the divisor plus its remainder; a proposition implies itself by the function giving its proof; a theorem is proved by the law its `by` names; ...laws `by` names in parentheses; ...laws its `by` names, one after the other; the Euclidean remainder is never negative
- Remaining 14 reds are the known ones in test_theory_verify(_wanted), not new.
- Native wax built: hello green with the tree's compiler (no build error noted)
- Compiler packed: yes (wax1-6f9abde07da786c6, 7.2M)
- Setup: 32 s; run: ~48 min
