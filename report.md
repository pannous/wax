# Cloud landing suite: land-cloud-fortysecond-release

## Setup warnings
none

- Branch: land-cloud-fortysecond-release 1d28ebd "test: the release branch and case-passed-by-name on the stack"
- First parent: 77b568a; main: 7d87167
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: certificates direct_run_proof_steps enum enum_page functions_calls functions_page guarded hello lambda_page matching modules native pattern_matching_page samples use 
- Areas run: all of them (every asked area has a result file); NOT RUN: none
- Baseline: ae2a9c8 (3 hours old), whole suite: 6715 ✓, 275 ✗ in 504 tests
- This run: wax tests: 751 ✓, 2 ✗, 6 ⊘ skipped in 21 tests, 6185 s
- NEWLY FAILING (1):
  - ✗ samples/graphics/ez_forest.wax prints its kept text: got <  --- status 124, said: , expected  (timeout, status 124)
- Still red as in baseline: wax/test_modules.wax "a compiled module and the program using it share the values of a file both use: got "0", expected "2""
- NEW lines (test file absent from baseline): none
- Newly passing: not computed (baseline is a whole-suite run, this is an areas run; the comparison counts only test files that ran: none of them newly pass)
- Native wax built: yes (hello green, 13 ✓ in 15 s)
- Compiler packed: yes (wax1-d3fa42fa7b58f044, 7.9M)
- Setup: 73 s; run: ~103 min (6185 s); test_certificates.sh alone took ~100 min.
