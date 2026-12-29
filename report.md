# Landing suite: land-cloud-def-body-semicolon

## Setup warnings
none

- Branch: land-cloud-def-body-semicolon, 64513c0, "test: def-body-semicolon in the cloud"
- First parent: not available (clone is shallow, HEAD^1 unresolvable); main: a5361b9
- Areas: from the commit's `cloud-areas:` line (not whole suite)
- Areas asked: charged_wanted constant_page functions functions_calls functions_returns global hello keyword_page rules samples variable_page
- Areas run: the same (all result files present; samples ran, 1211 s)
- Baseline: 7293cbc, 3 hours ago (chore: wax full suite 6429 ✓, 288 ✗ in 501 tests)
- This run: wax tests: 396 ✓, 8 ✗, 3 ⊘ skipped in 15 tests, 1448 s; failed: test_charged_wanted.wax test_functions_wanted.wax
- Baseline summary: 6429 ✓, 288 ✗, 23 ⊘ skipped in 501 tests
- NEWLY FAILING: none (all 8 red lines are also red in the baseline)
- NEW lines: 0
- NEWLY PASSING: 0 among the test files that ran
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-c289aa3475217f45, 7.2M)
- Setup: 33 s; run: ~24 min

Red lines (all pre-existing): square_english, after-to definition head, English To definition, read_global body, global reads variable, in braces : data/:= getter, interpret runs a block, o = {s1: a+b, s2 := a+b}.
