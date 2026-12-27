# Cloud landing suite: land-cloud-shown-names

## Setup warnings
none

Branch: land-cloud-shown-names, 9391a7b "test: types shown as the program writes them, the whole suite"; first parent 1864575; main 6e8ed78.
Areas: whole suite (no cloud-areas line). Areas asked: (none). Areas run: whole suite.
Baseline: main test/results.txt, commit 28cd9d7 (15 minutes old): wax tests: 6249 ✓, 311 ✗, 23 ⊘ skipped in 497 tests, 7329 s
This run: wax tests: 6282 ✓, 309 ✗, 23 ⊘ skipped in 498 tests, 9498 s

NEWLY FAILING: none
NEW (test file absent in baseline): none
NEWLY PASSING: 2
- a parameter that stays meets a result that is a function
- wax --sandbox refuses a process

Run's own "regressions, red and not in test/reds.txt": wax/test_guardrails.wax: boxed-any (also red in the baseline, so not new vs main).
Killed by guard: 2 tests (see run.txt "Killed" lines).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1, 8.3M).
Setup: 29 s. Run: ~158 min.
