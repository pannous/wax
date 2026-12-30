INCOMPLETE: native (asked, skipped by run.sh as unchanged since origin/main)

# Cloud landing suite: land-cloud-retyped-hint

## Setup warnings
none

Branch: land-cloud-retyped-hint 4b44b7d "feature(minor): a hint where one missing result type has over a hundred functions typed twice"; first parent 0834086; main 0834086.
Areas (from the commit's cloud-areas line): hello functions_calls rules native samples modules
Areas asked: hello functions_calls modules native rules samples
Areas run: hello functions_calls rules samples modules. NOT RUN: native (test_native.sh skipped by run.sh: nothing under the native paths changed since origin/main).
Baseline: 8e783c6 (51 minutes old) full suite, 6697 ✓, 284 ✗ in 504 tests.
This run: wax tests: 302 ✓, 1 ✗, 3 ⊘ skipped in 7 tests, 2395 s; failed: wax/test_modules.wax
NEWLY FAILING: none (the one red, "a compiled module and the program using it share the values of a file both use: got "0", expected "2"", is in the baseline too).
NEW lines (file not in baseline): none.
Newly passing: 0.
Native wax built: hello passed (no build error noted). Compiler packed: yes (wax1-b28d7eac0512da3b, 7.7M).
Setup 33 s; run about 40 minutes.
