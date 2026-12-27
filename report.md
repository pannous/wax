# Cloud landing suite: land-cloud-i64-largest-refused

## Setup warnings
none

- Branch: land-cloud-i64-largest-refused, 824bdbe, "as i64 works its value out as an exact int and converts once, 2^63 - 1 as i64 is the largest word"
- First parent: not determined (git fetch --deepen=1 failed: "Needed a single revision"); main: 145ae3f
- Areas: from the cloud-areas line (not the whole suite)
- Areas asked: bigint_wanted bits conversion_page conversion_wanted direct_run_proof_steps fast_ints_wanted hash hash_fast int_page language_proof number_page number_wanted numbers overloading overloading_wanted samples subtype_wanted 
- Areas run: all asked areas have result files (plus subtype_wanted, which was also listed); NOT RUN: none
- Baseline: 6e73e9a, 2 hours old, full suite "6144 ✓, 320 ✗ in 493 tests"
- This run: wax tests: 306 ✓, 20 ✗, 3 ⊘ skipped in 19 tests, 2345 s
- NEWLY FAILING: none (20 red lines, all also red in baseline by test name)
- NEW lines (files absent from baseline): none
- Newly passing: 0 within the compared files
- Native wax built: hello green with the tree's compiler (no build errors noted)
- Compiler packed: yes (wax1-97f03b4d71abbd4e, 5.3M)
- Setup: 33 s; run: ~39 min
