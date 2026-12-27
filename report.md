# Cloud landing suite: land-cloud-logic-made

## Setup warnings
none

- Branch: land-cloud-logic-made, 1b28b46, "test: the checker's proof with the laws of equality and truth"
- First parent: f0f86dc; main: 1bf7477
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: checker_proof
- Areas run: checker_proof (test/wax/test_checker_proof.sh)
- Baseline: 021e2af (64 minutes old, full suite); it holds no checker_proof results, so the comparison is only against absolute reds.
- Baseline summary: wax tests: 6295 ✓, 309 ✗, 23 ⊘ skipped in 499 tests, 10704 s; failed: test_R_wanted.wax test_agnostic_wanted.wax test_ampersand_wanted.wax test_app_wanted.wax test_async_wanted.wax test_block_wa
- This run: wax tests: 10 ✓, 0 ✗, 0 ⊘ skipped in 1 tests, 2376 s
- Newly failing: none (0 red lines)
- NEW lines by file: test_checker_proof.sh: 10 ✓ (baseline lacks the file)
- Newly passing: 0 (nothing in baseline for this area)
- Hello: 13 ✓, 0 ✗, 10 s; the tree's compiler built (wax1-6210d603c5bb0735); no native build error noted.
- Compiler packed: yes, wax1-6210d603c5bb0735 (6.9M)
- Setup: 57 s; run: ~40 minutes (2376 s test, one lean-heavy script)
