# Cloud landing suite: land-cloud-thirtysixth-closed

## Setup warnings
none

- Branch: land-cloud-thirtysixth-closed, 91a1052, "test: the closed stack before the refresh"; first parent f49a787; main 0834086
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: cli haskell hello lambda_page lambda_wanted library lists modules packages python rules samples use
- Areas run: the same; every one has a result file (library_names_wanted, lists_page, lists_wanted, use_page, use_wanted came with them). NOT RUN: none
- Baseline: 3813c60, 6 hours old, full suite 6663 ✓, 275 ✗
- This run: wax tests: 712 ✓, 1 ✗, 3 ⊘ skipped in 20 tests, 2223 s; failed: wax/test_modules.wax
- NEWLY FAILING: none
- The one red line, also red in the baseline (old red): `✗ a compiled module and the program using it share the values of a file both use: got "0", expected "2"`
- NEW lines: 0
- Newly passing: the comparison covered only the files that ran; the 272 raw count is the baseline's reds in files this run did not run, so no real newly passing count
- Native wax built: yes (hello green in 8 s)
- Compiler packed: yes, wax1-e0004e4855cdcef7, 7.7M
- Setup: 32 s; run: about 37 min
- Note: the run printed 5 "Killed" lines from the guard; the summary is clean (samples passed).
