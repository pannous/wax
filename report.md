# Landing suite: land-cloud-joined-twentyeight

## Setup warnings
none

- Branch: land-cloud-joined-twentyeight, 03f209a, "test: the following batch with names beyond ASCII"; first parent c5a8b72; main 67aa4c4
- Areas asked: certificates check cli errors file files hello modules sandbox site theory_verify 
- Areas run: hello certificates sandbox cli files file modules errors theory_verify site check (areas run, from the commit's cloud-areas line)
- Baseline: 28cd9d7, 38 min old: 6249 ✓, 311 ✗ in 497 tests (whole suite)
- This run: 587 ✓, 24 ✗, 0 skipped in 17 tests, 3369 s (56 min). Red files: test_errors_wanted, wax/test_cli_wanted, wax/test_modules, wax/test_theory_verify, wax/test_theory_verify_wanted
- NEWLY FAILING (by name vs baseline): none (all 24 red names are red in the baseline too)
- NEW lines (file absent from baseline): none found
- Newly passing: not determined per file (result lines carry no file name; baseline comparison covers the whole suite)
- Native wax built: yes (hello green, 13 ✓ in 7 s). Compiler packed: yes, wax1-5c3569603d6e7e72 (5.7M)
- Setup: 27 s. Samples folder present. Note: job-slot.sh warned of slots held 600 s by verify.wasm/check.wasm; guarded.sh recycled them.
