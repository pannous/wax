# Landing suite: land-cloud-map-prints-1

## Setup warnings
none

- Branch: land-cloud-map-prints-1 dfa5bd7 "test: areas of map-prints on main"; first parent 30bab77; main 6899916
- Areas asked (from the commit's cloud-areas line, 35 areas): check checker_proof closure_page direct_run_proof_steps each_wanted effects effects_refusals_wanted effects_wanted enum_page functions_calls functions_library functions_page inner_functions_page lambda_page lambda_wanted law_runs laws_page list lists lists_page lists_wanted matching_lists proof_page proof_wanted rules samples theory theory_elaborate theory_induction theory_logic theory_proof_steps theory_values theory_verify types types_own 
- Areas run: the same, expanded to 60 test files (61 tests). Nothing NOT RUN; samples were present and ran.
- Baseline: main test/results.txt at 6899916, 11 hours old (full suite 6281 ✓, 310 ✗, 23 ⊘ in 500 tests)
- This run: wax tests: 1353 ✓, 153 ✗, 2 ⊘ skipped in 61 tests, 4165 s (~69 min)
- Native wax built: hello green on the tree's wax. Compiler packed: yes (wax1-1002c1037777175d, 5.8M)
- Setup: 43 s

## NEWLY FAILING (3)
- ✗ samples/acceleration/gpu_f16.wax prints its kept text: got status 1, said: this any holds a value of another type than the list<any> wanted (write `as list<any>` to copy a list of other items, `cast list<any>` to make a class of each map in it) at lib/host/native/gpu.wax:1727:38
- ✗ test_enum_page.wax compiled and ran: test/test_enum_page.wax line 80:101: no map takes (list<Level>, Type); the nearest:
- ✗ test_functions_page.wax compiled and ran: test/test_functions_page.wax line 144:76: no map takes (list<int>, Type); the nearest:

All three look like the map/Type-argument change of this branch.

## NEW lines (test file absent from baseline): none found
## NEWLY PASSING: 1 (✗ test_theory_verify.wax compiled and ran), by name within the files that ran
The other 150 red lines are also red on main's baseline.
