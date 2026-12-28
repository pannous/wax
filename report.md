# Cloud landing suite: land-cloud-format-leaves-files

## Setup warnings
none

- Branch: land-cloud-format-leaves-files 37cc40c "test: wax format keeps what was written, a negated decimal takes a power"; first parent 55cd37a; main 44ee516
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: compress format_wanted hello native number_wanted numbers numbers_written samples
- Areas run: all 8 (every test file has a result file), none INCOMPLETE, none NOT RUN
- Baseline: e6a8abd, 20 minutes old (full suite: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests)
- This run: wax tests: 361 ✓, 3 ✗, 6 ⊘ skipped in 8 tests, 1509 s
- NEWLY FAILING: none. The 3 reds (all in test_number_wanted.wax) are also red in the baseline:
  - 0.3̅ * 3: nothing defines ̅
  - text((1/3) as decimal): nothing defines as
  - text(real_x / 3): got "2/3", expected "0.6̅"
- NEW lines: none
- Newly passing: not computed. Only 8 test files ran, so the baseline comparison cannot tell a pass from a test that didn't run.
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-51503550523f4005, 7.2M)
- Setup: 39 s; run: about 25 min
