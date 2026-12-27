# Cloud landing suite: land-cloud-own-word-trial

## Setup warnings
none

Branch: land-cloud-own-word-trial, 2e2f385, "chore: cloud run of the own word trial, not for landing"; first parent b489206; main baacf12.
Areas: cloud-areas line (not whole suite). Areas asked: binding class_page each enum_page errors for_page functions functions_calls functions_library library_names_wanted lists lists_page loops module_types modules modules_wanted numbers operator_page operator_wanted operators operators_wanted overloading overloading_wanted rules samples shared_library standard_library theory_overloads 
Areas run: 37 test files ran (the asked areas' tests); no missing areas detected, no NOT RUN.
Baseline: ae7c959 (39 minutes old) wax tests: 6282 ✓, 309 ✗, 23 ⊘ skipped in 498 tests, 11192 s; failed: test
This run: wax tests: 1110 ✓, 20 ✗, 3 ⊘ skipped in 37 tests, 2197 s
Failed files: test_errors_wanted, test_functions_wanted, test_operator_wanted, wax/test_functions, wax/test_modules, wax/test_operators_wanted, wax/test_overloading_wanted, wax/test_theory_overloads

NEWLY FAILING (2), both in wax/test_functions.wax, not in test/reds.txt:
✗ a function every program has, redefined for a library type of its parameter's kind, is refused at the definition
✗ a function every program has, redefined for types it takes already, is refused at the definition
Full lines: got "" instead of the expected refusals ("line 1:1: missing is a function every program has" / "line 1:1: odd is a function every program has").
NEW lines: 0.
Newly passing: not attributable per file from the baseline (name-only comparison); none among the ran files' tests seen.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (5.7M).
Setup: 36 s. Run: 36 min.
