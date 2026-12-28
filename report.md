# Cloud landing suite: land-cloud-todo-samples-run-4

## Setup warnings
none

- Branch: land-cloud-todo-samples-run-4, aecf65b, "chore: cloud run of todo-samples-run on main"
- First parent: not available (clone is shallow; deepen failed). main: b905d4e
- Areas: from the commit's cloud-areas line: site samples native cli. Areas asked: site samples native cli. Areas run: site samples cli (native skipped by run.sh: nothing under native paths changed since origin/main) — treated as INCOMPLETE for native only by that rule.
- Baseline: d15daec, 3 hours ago (full suite: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests)
- This run: 57 ✓, 2 ✗, 3 ⊘ skipped in 5 tests, 2150 s; failed: wax/test_cli_wanted.wax wax/test_samples.sh
- NEWLY FAILING (vs baseline, by test name):
✗ samples/web/page_custom_event.wax prints its kept text
  full line: ✗ samples/web/page_custom_event.wax prints its kept text: got < <!doctype html><html><head></head><body><div><button>Save</button><p>nothing saved yet</p></div></body></html> --- , expected 
- NEW lines: none
- Newly passing: not meaningful for an areas run (the baseline holds all tests); not counted.
- Red lines of this run:
✗ an error in the debug build mode names its file and line: got no, expected yes
✗ samples/web/page_custom_event.wax prints its kept text: got < <!doctype html><html><head></head><body><div><button>Save</button><p>nothing saved yet</p></div></body></html> --- , expected 
- test_samples.sh hit the 1800 s guard ("took 1799 s"), so its red/green set may be truncated.
- Native wax built: yes (hello green). Compiler packed: yes (7.3M).
- Setup: 367 s; run: 35 min
