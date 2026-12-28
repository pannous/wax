# Cloud landing suite: land-cloud-widening-settles

## Setup warnings
none

- Branch: land-cloud-widening-settles, f66edc6 "chore: cloud run of widening-settles on main"; first parent 86311bf; main 581bf9b
- Areas: from the commit's cloud-areas line. Areas asked: conversion conversion_page dynamic function_pointer_wanted functions functions_calls functions_library functions_page functions_returns functions_wanted inner_functions_page lambda_page lambda_wanted lists modules rules types 
- Areas run: all asked (26 test files ran, including test_hello.sh)
- Baseline: main d15daec, 80 min old (a full-suite run): 6429 ✓, 288 ✗, 23 ⊘ in 501 tests
- This run: 855 ✓, 5 ✗, 0 ⊘ skipped in 26 tests, 338 s; failed: test_functions_returns.wax test_functions_wanted.wax wax/test_modules.wax
- Native wax built; compiler packed (wax1-08ab823f7c9a1aa3, 7.2M); setup 310 s; run 5.8 min

## NEWLY FAILING (1)
✗ test_functions_returns.wax compiled and ran
(run.txt also lists it as red and not in test/reds.txt; the file has no line in the baseline)

## Still red as in baseline (4)
- To square_english a number: return it times it
- an English To definition, as to defines
- after to a definition head needs no parentheses
- a compiled module and the program using it share the values of a file both use: got "0", expected "2"

NEW lines (file not in baseline): test_functions_returns.wax (1). Newly passing: 0.
