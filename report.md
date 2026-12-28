INCOMPLETE: unknown_names suggestions raise (no test of these areas exists in the tree: run.txt said "no test of unknown_names")

# Landing suite: land-cloud-now-stack-hint

## Setup warnings
none

- Branch: land-cloud-now-stack-hint, b87c930 "test: the stack with input-type-hint"; first parent 3005285; main 6899916
- Areas asked: branch_review errors hello html markup raise suggestions types unknown_names
- Areas run: hello types branch_review errors markup html (commit had a cloud-areas line, not the whole suite)
- NOT RUN: unknown_names, suggestions, raise (no tests)
- Baseline: 6899916 9 hours ago (chore: wax full suite 6281 ✓, 310 ✗, 23 ⊘ in 500 tests)
- This run: wax tests: 246 ✓, 7 ✗, 0 ⊘ skipped in 11 tests, 292 s; failed: test_errors_wanted.wax test_markup_wanted.wax
- NEWLY FAILING: none (all 6 distinct red names also red in baseline)
- NEW lines: 0
- NEWLY PASSING: not attributable per file in the baseline; 0 of the ran files' names
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-57064cf7c2ab8289, 5.8M)
- Setup 33 s; run 309 s (about 5 min)
