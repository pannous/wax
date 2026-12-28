# Landing suite: land-cloud-capital-constant-type-2

## Setup warnings
none

- Branch: land-cloud-capital-constant-type-2 @ 06c9af4 "test: second trial of the capital constants and bare optionals"
- First parent c3bf234; main 581bf9b
- Areas: from cloud-areas line (not whole suite). Areas asked: constant_page constant_wanted direct_run_proof_steps enum functions hello lambda list lists map_helpers maps_page matching optional overloading rules samples types variable_page . Areas run: 38 test files ran (all asked areas have result files).
- Baseline: d15daec (3 hours old): 6429 ✓, 288 ✗ (full suite)
- This run: wax tests: 907 ✓, 9 ✗, 3 ⊘ skipped in 38 tests, 2233 s; failed: test_functions_wanted.wax test_optional_wanted.wax
- NEWLY FAILING (1): ✗ a block gives a list?: got "bare_list_block.wax line 1:39: no present takes (list?); the nearest: present(x: T?) as bool ..." (wax/test_types.wax, listed as a regression, not in test/reds.txt)
- NEW lines (file absent from baseline): none found
- Newly passing: the other baseline reds outside the asked areas are simply not in this run (comm shows ~279 absent); the 8 other reds here were already red in baseline.
- Native wax built: yes (hello green). Compiler packed: yes (wax1-8ad46adbc8c51507, 7.2M)
- Setup 58 s; run ~37 min (2233 s)
