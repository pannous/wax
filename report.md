# Landing suite: land-cloud-library-shaped-once-2

## Setup warnings
none

- Branch: land-cloud-library-shaped-once-2, 73c9a24, "fix: a kept module holds every line whose reading declares something"
- First parent: b27294e5 (from the commit's parent field; shallow rev-parse failed). main: 46465c7
- Areas: cloud-areas line present. Asked: samples native cli library. Run: test_cli, test_cli_wanted, test_hello, test_library, test_native, test_samples (the 7 tests include hello). Nothing missing, no NOT RUN, samples were present.
- Baseline: 2366a25 (49 min old): 6058 ✓, 338 ✗ (full suite). This run: 379 ✓, 2 ✗, 4 ⊘ skipped in 7 tests, 1833 s.
- NEWLY FAILING: none. Both reds are already red in the baseline:
  - ✗ wax --sandbox refuses a process: got 0, expected 1
  - ✗ an error in the debug build mode names its file and line: got no, expected yes
- NEW lines (test files not in baseline): none found.
- Newly passing: 0 (areas comparison).
- Native wax built: yes (hello green). Compiler packed: yes (wax1-4b5c639e5da727d1, 5.1M).
- Setup 31 s, run 31 min.
