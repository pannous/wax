# Cloud landing suite: land-cloud-after-release-3b

## Setup warnings
none

Note: the trigger named land-cloud-verdict-by-order; the routine's rule took the newest unclaimed branch, land-cloud-after-release-3b.

- Branch: land-cloud-after-release-3b a33f7f2 "test: a given type kept in a dispatcher, beside the branches that wait for the tag"; first parent 76163c5; main 00c6397
- Areas: from cloud-areas line (not whole suite)
- Areas asked: array direct_run_proof_steps dynamic functions functions_calls samples type_page types
- Areas run: same (17 tests, 20 result files)
- Baseline: 7293cbc, 3 hours ago, whole suite: 6429 ✓, 288 ✗ in 501 tests
- This run: wax tests: 518 ✓, 4 ✗, 3 ⊘ skipped in 17 tests, 1416 s
- NEWLY FAILING (1): ✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes] (wax/test_functions.wax; red, not in test/reds.txt)
- Other 3 red lines (square_english x2, add_to) are red in the baseline too.
- NEW lines: none. Newly passing: not computed (baseline holds the whole suite, run was areas only).
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-ac0e1f4bc2cb2d89, 7.6M)
- Setup: 120 s; run: 23 min
