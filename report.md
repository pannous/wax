# Cloud landing suite: land-cloud-several-forms-name

## Setup warnings
none

- Branch: land-cloud-several-forms-name, 1130bc5, "chore: cloud run of several-forms-name"; first parent 1818e29; main f386dc2
- (land-cloud-started-proven was already claimed by a concurrent run, so this run took the next unclaimed branch.)
- Areas: from the commit's cloud-areas line, not the whole suite. Areas asked: functions_calls lambda_page reflection samples self types. Areas run: all six (12 test files).
- Baseline: 28cd9d7, 4 hours old, full suite "6249 ✓, 311 ✗ in 497 tests"
- This run: wax tests: 272 ✓, 1 ✗, 4 ⊘ skipped in 12 tests, 1840 s; failed: test_reflection_wanted.wax
- NEWLY FAILING: none. The single red (`f.name`: "nothing defines name, neither as a function nor as a field of function") is on the baseline's red list.
- NEW lines: none. NEWLY PASSING: 0 (among the test files that ran).
- Native wax built: hello green with the tree's compiler. Compiler packed: yes (wax1-9fe66bd1e6f555f5, 5.7M). Setup: 33 s. Run: about 31 minutes.
- NOT RUN: none.
