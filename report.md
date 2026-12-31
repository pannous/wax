# Cloud landing suite: land-cloud-ini-keys

## Setup warnings
none

- Branch: land-cloud-ini-keys, caca0e85, "test: to_ini refuses names it cannot hold"; first parent 5929f595; main 84d9460e
- Areas: from the commit's cloud-areas line: hello ini library modules
- Areas asked: hello ini library modules
- Areas run: hello (test_hello.sh), ini (test_ini.wax), library (test_library.sh, test_library_names_wanted.wax), modules (wax/test_modules.wax, wax/test_modules_wanted.wax)
- Baseline: dd002240 (39 minutes old, hourly full suite): 6819 ✓, 272 ✗ in 505 tests
- This run: wax tests: 355 ✓, 1 ✗, 0 ⊘ skipped in 6 tests, 1807 s; failed: wax/test_modules.wax
- NEWLY FAILING: none. The one red line ("a compiled module and the program using it share the values of a file both use: got "0", expected "2"") is in wax/test_modules.wax, which the baseline also lists as failed (same test name, an old red).
- NEW lines (files absent from baseline): none
- NEWLY PASSING: 0
- NOT RUN: none
- Native wax built: yes (hello green, 13 ✓ in 7 s)
- Compiler packed: yes, wax1-438d21b114b1077b, 8.0M
- Setup: 56 s; run: about 30 minutes (1807 s)
- Note: two tests were killed by scripts/guarded.sh (caps) during the run; their results show in the red/green counts above.
