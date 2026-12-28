INCOMPLETE: native (runner skipped test_native.sh: unchanged vs origin/main)

# Cloud landing suite: land-cloud-missing-in-list-2

## Setup warnings
none

- Branch: land-cloud-missing-in-list-2, 2395cb4, "fix: x in xs finds a missing value in a list that holds one"
- First parent: f6930a2; main: 44ee516
- Areas: cloud-areas line (not the whole suite)
- Areas asked: class_page direct_run_proof_steps dynamic enum_page equality equality_page equality_wanted functions_calls json_class list list_join_wanted lists lists_page lists_wanted map_helpers maps_page matching matching_lists native operators optional_page optional_wanted overloading packages range_page ranges samples subtype_lists_wanted 
- Areas run: all asked except native (skipped by the runner); 33 tests ran (test_native.sh reported "not run: nothing under native changed since origin/main", so native was skipped by the runner)
- Baseline: 44ee516 45 minutes ago — 6417 ✓, 300 ✗, 23 ⊘ in 501 tests
- This run: wax tests: 878 ✓, 10 ✗, 3 ⊘ skipped in 33 tests, 2269 s
- NEWLY FAILING: none (all 10 red lines are also red in the baseline, compared by test name)
- NEW lines (file absent from baseline): none found
- Newly passing: not computable per file (baseline lines carry no file name); no run-side line is missing
- Failed files: test_equality_wanted, test_optional_wanted, test_subtype_lists_wanted, wax/test_operators_wanted, wax/test_overloading_wanted
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (7.2M)
- Setup: 42 s. Run: about 38 min.
- NOT RUN: wax/test_native.sh (runner skipped it as unchanged). Samples ran: wax/test_samples.sh green, 3 GPU samples skipped (no libwgpu_native)
