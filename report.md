# Cloud landing suite: land-cloud-cast-on-main

## Setup warnings
none

- Branch: land-cloud-cast-on-main 9bc78ac "test: cast then operator on today's main"; first parent f0506fd; main 6fb54f5
- Areas: from the commit's cloud-areas line (not whole suite)
- Areas asked: as_page class_page conversion functions hello operators return_page return_wanted 
- Areas run: hello as_page operators return_page return_wanted functions class_page conversion (17 test files, all with result files); NOT RUN: none
- Baseline: e5305cb, 3 hours old (full suite 6539 ✓, 287 ✗ in 502 tests)
- This run: wax tests: 520 ✓, 10 ✗, 0 ⊘ skipped in 17 tests, 634 s
- Failed files: test_functions_wanted.wax, test_return_wanted.wax, wax/test_operators_wanted.wax (all three already red in the baseline)
- NEWLY FAILING: none (all 10 red lines are in the baseline by name)
- NEW lines (test files absent from baseline): none
- NEWLY PASSING: not attributed (the baseline's lines carry no file, so a per-area comparison is not possible)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-01e8058e066022c9, 7.8M)
- Setup: 44 s; run: about 10.5 min
