# Cloud landing run: land-cloud-clearer-refusals

## Setup warnings
none

- Branch: land-cloud-clearer-refusals d3a1122 "chore: cloud run of clearer-refusals on main"; first parent b0f9579; main 7293cbc
- Areas: from commit's cloud-areas line (not the whole suite)
- Areas asked: equality equality_page functions list lists lists_page overloading proof_refusals_wanted texts theory_elaborate type_page 
- Areas run: functions overloading list lists lists_page texts theory_elaborate proof_refusals_wanted type_page equality_page equality (22 test files)
- Baseline: main test/results.txt, commit 7293cbc, 53 minutes old: 6429 ✓, 288 ✗ in 501 tests
- This run: wax tests: 809 ✓, 47 ✗, 0 skipped in 22 tests, 553 s
- NEWLY FAILING: none (all 47 red names also red in baseline)
- NEW lines (test file absent in baseline): none detected
- NEWLY PASSING: not determined (result names carry no file prefix, so area-restricted comparison wasn't possible)
- Also printed: 'fixed, green now': wax/test_proof_refusals_wanted.wax: an axiom is reported
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-61657158451a4971, 7.2M)
- Setup seconds: ~279 (toolchain+hello); run: ~9.2 min
