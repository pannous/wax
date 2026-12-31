# Landing suite: land-cloud-wip-subtype-text

## Setup warnings
none

- Branch: land-cloud-wip-subtype-text, 12e5a812 "test: where T is int, the whole suite in the cloud"
- First parent: e47f19db; main: d9f45f19
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all (505 test files, all with results). NOT RUN: none. Samples folder present.
- Baseline: 1ed4849b (47 minutes old): 6855 ✓, 275 ✗ in 508 tests
- This run: wax tests: 6823 ✓, 274 ✗, 23 ⊘ skipped in 505 tests, 11149 s
- NEWLY FAILING (2):
  - ✗ a call that empties an optional ends that the if found it present: got [no, no, no], expected [yes, yes, yes]
  - ✗ an optional emptied in an arm or a loop is no longer known present after it: got [no, no, no], expected [yes, yes, yes]
- NEW lines (test file absent from baseline): none found
- NEWLY PASSING: 3
  - a proposition with a witness stands beside a page's markup
  - an enum whose case holds a proof of not p compiles
  - an enum's parameter p is its own, not the p of a library
- Native wax: built (hello green, 13 ✓)
- Compiler packed: yes (wax1-0f143663b2a37abc, 8.0M)
- Setup: ~ 1 min of toolchain; run ~186 min (11149 s)
- Note: a first run.sh start printed nothing to its log; the run completed under it and its output file was shared with a second refused start.
