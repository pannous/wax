INCOMPLETE: native (test_native.sh not run: nothing under its paths changed since origin/main)

# Landing suite: land-cloud-fetch-typed

## Setup warnings
none

- Branch: land-cloud-fetch-typed 7a994223 "test: fetch-typed in the cloud"; first parent 35b8cf60; main c0af4027
- Areas asked: cli files guardrails modules native packages process sandbox script_wanted serve shell site 
- Areas run: process shell script_wanted packages modules cli sandbox serve files site guardrails (native skipped by the runner); explicit cloud-areas line, not the whole suite
- Baseline: 381cc728, 6 hours old: wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 9801 s; fai (whole suite)
- This run: wax tests: 287 ✓, 7 ✗, 0 ⊘ skipped in 14 tests, 517 s; failed: wax/test_guardrails.wax wax/test_modules.wax 
- NEWLY FAILING: none
- NEW lines (test file not in baseline): none
- NEWLY PASSING: 0 among the files that ran
- Red lines, all already red in the baseline (wax/test_guardrails.wax: one-fit, long-file, same-shape, one-owner, in-tree, copied-growth; wax/test_modules.wax: "a compiled module and the program using it share the values of a file both use: got 0, expected 2")
- NOT RUN: test_native.sh
- Native wax built: yes, hello green (13 ✓); compiler packed: yes (7.9M)
- Setup: 27 s; run: ~9 min (517 s)
