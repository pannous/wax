# wax landing suite (cloud): land-cloud-check-refusal-fails-2

## Setup warnings
none

- Branch: land-cloud-check-refusal-fails-2, 37f67e82 "test: wax verify fails where the check refuses a definition"; first parent d16c5531; main 5e42b956
- Areas: from a `cloud-areas:` line: hello native (not the whole suite)
- Areas asked: hello native
- Areas run: hello (step 1 check: 13 ✓, 0 ✗), native (192 ✓, 0 ✗, 3 ⊘)
- Summary: `wax tests: 192 ✓, 0 ✗, 3 ⊘ skipped in 1 tests, 1267 s` (hello: `13 ✓, 0 ✗ in 1 tests, 8 s`)
- Baseline: 59eb03c5, 3 hours old, `6737 ✓, 273 ✗` full suite; its red list holds no test_native.sh line
- Newly failing: none
- NEW lines: none
- Newly passing: 0
- Native wax built: yes (tree's compiler wax1-69ca3819e5d0dd08 built)
- Compiler packed: yes (7.9M)
- Setup: about 4 min toolchain; run 21 min
- Note: I started a second native run by mistake while the first was still going (it only waited for the first); the summary line above is from the first, complete run.
