# Cloud landing suite: land-cloud-missing-in-list

## Setup warnings
none

Branch: land-cloud-missing-in-list, ba3a0cf, "fix: a missing value is found in a list that holds one, by in, contains and has"
First parent: f6930a2 (clone shallow); main: 32efa78
Areas asked (cloud-areas line): lists lists_page lists_wanted list list_join_wanted map_helpers maps_page optional_page optional_wanted equality equality_page equality_wanted matching matching_lists functions_calls overloading operators json_class class_page enum_page range_page ranges subtype_lists_wanted native samples dynamic direct_run_proof_steps
Areas run: those areas (32 tests; test_native.sh skipped by the runner as unchanged)
Baseline: 6899916, 14 hours old (full suite: 6281 ✓, 310 ✗)
This run: wax tests: 755 ✓, 12 ✗, 0 skipped in 32 tests, 351 s
Native wax built: yes (hello 13 ✓). Compiler packed: yes. Setup 43 s.

## NEWLY FAILING (8)
Common cause in every one: wax-seed/types.wasm/maps.wax line 80:89: a value any holds is tested for references and plain values, not this type: (Prim boxed_test x2); then wax-beside: wax/extensions/packages/fetch.wax did not compile; run: cannot start.
- test_direct_run_proof_steps.wax compiled and ran
- test_equality.wax compiled and ran
- test_matching.wax compiled and ran
- test_operators.wax compiled and ran
- test_operators_wanted.wax compiled and ran
- test_overloading.wax compiled and ran
- test_overloading_wanted.wax compiled and ran
- test_samples.sh exited 1
(the baseline's samples red is another line, ez_forest, status 124)
NEW lines in files absent from baseline: none found
Newly passing: 304 by name comparison (mostly baseline reds of files not run in this areas run; not meaningful)
