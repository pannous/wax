INCOMPLETE: generics (no test of that area exists: "no test of generics, not run")

# Landing suite: land-cloud-map-as-generic-3

## Setup warnings
none

- Branch: land-cloud-map-as-generic-3, 30d48560 "test: typed maps after the rebase"; first parent 24d70854; main ff2464e2
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: conversion generics json_class self
- Areas run: conversion, json_class, self (test files: test_conversion, test_conversion_page, test_conversion_wanted, test_json_class, wax/test_self.sh)
- Baseline: e02caede, 36 minutes old (main's full suite: 6762 ✓, 276 ✗ in 504 tests)
- This run: wax tests: 125 ✓, 0 ✗, 1 ⊘ skipped in 5 tests, 617 s
- NEWLY FAILING: none. NEW lines: none. NEWLY PASSING: 0 (none of these files are red in the baseline).
- NOT RUN: none besides the missing generics area
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-f6dc627d03a73094, 8.0M)
- Setup: 39 s; run: about 10 min
