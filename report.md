# Cloud landing suite: land-cloud-map-like-list-main

## Setup warnings
none

NEWLY FAILING (1; the only failure not in the baseline):
- ✗ test_conversion.wax compiled and ran — test/test_conversion.wax line 143:62: this gives Kept<any>, the name holds Kept<int>: to hold both, declare it list<Kept<any>> where it is made: converted_kept(start: T) as Kept<T> := held_any(Kept(start)) as Kept<T>; line 145:85: this calls converted_kept, which wax refuses

Branch: land-cloud-map-like-list-main, 1b36567, "chore: cloud run of map-like-list on main"; first parent unavailable (deepen fetch failed); origin/main eb9e9ac0
Areas: cloud-areas line present (not whole suite)
Areas asked: conversion data direct_run_proof_steps functions_calls json json_class lambda_page language_proof list lists lists_page map_helpers maps_page rules samples storage subtype_lists_wanted types 
Areas run: all asked (30 test files incl. samples; samples folder present). INCOMPLETE not triggered.
Baseline: 1ed4849b, 2 hours old, whole suite: 6855 ✓, 275 ✗ in 508 tests
This run: wax tests: 862 ✓, 2 ✗, 3 ⊘ skipped in 30 tests, 1412 s; failed: test_conversion.wax 
Other red: test_subtype_lists_wanted.wax ("an any's value as an optional subtype is the value": no check takes (text, positive?, int)) — also red in baseline.
NEW lines (test files absent from baseline): none found
NEWLY PASSING vs baseline restricted to files not run: ignore the count 272 (baseline holds the whole suite); none from ran files.
Native wax built: yes (hello green). Compiler packed: yes (wax1-ffe6f10d2f082196, 8.0M). Setup 29 s. Run 23 min.
