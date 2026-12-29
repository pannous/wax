# Cloud landing suite: land-cloud-ninth

## Setup warnings
none

Branch: land-cloud-ninth 91da255 "test: blocks that write have State, proofs read where they stand"; first parent 8ed5e8d; main d75316b.
Areas: from the commit's cloud-areas line (63 areas). Areas asked: 54 names; Areas run: 63 test files ran (test_native.sh skipped by its own rule: nothing under its paths changed since origin/main).
Baseline: c3c3cc1, 15 minutes old, "wax full suite 6568 ✓, 287 ✗ in 502 tests ...".
This run: wax tests: 1492 ✓, 137 ✗, 3 ⊘ skipped in 63 tests, 7563 s
Baseline: 6568 ✓, 287 ✗, 23 ⊘ in 502 tests (whole suite)

NEWLY FAILING: none (all 137 distinct red names are also red in the baseline).
NEW lines (file absent from baseline): none found by name.
NEWLY PASSING: not separable per file (baseline lines carry no file); 148 baseline red names are absent here, mostly from test files not asked for. The run reports test_theory.wax and test_theory_verify.wax as "fixed, green now" (listed in test/reds.txt).
NOT RUN: test_native.sh (skipped by its rule, see above); samples ran (samples folder present).
Native wax built: hello passed with the tree's compiler (no native build errors noted). Compiler packed: yes (wax1-a6467076f4c4e6bf, 7.8M).
Setup: 35 s. Run: about 126 minutes.
