# Landing suite: land-cloud-law-reading-1

## Setup warnings
none

- Branch: land-cloud-law-reading-1 @ 1578734 "test: areas of law-reading on main"; first parent 1ee5205; main 07bd109
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: check checker_proof direct_run_proof_steps enum_letters_wanted enum_page functions_calls law_runs laws_page proof_page proof_refusals_wanted proof_wanted rules samples subtype_laws subtype_page theory theory_connectives theory_elaborate theory_induction theory_logic theory_proof_steps theory_statements theory_subtypes theory_values theory_verify types types_own 
- Areas run: all asked areas have a result file (none missing); samples ran (samples folder present)
- Baseline: 021e2af, 66 minutes old at run time (main full suite): 6295 ✓, 309 ✗, 23 skipped in 499 tests
- This run: 1148 ✓, 131 ✗, 3 skipped in 49 tests, 3831 s
- NEWLY FAILING: none (0 of the 131 red tests are absent from the baseline's reds)
- NEW lines (test files the baseline lacks): none seen
- Newly passing: 176 by name, but the baseline covers the whole suite, so this count is inflated (names from tests outside this areas run are not compared per file); not a real signal
- Red files: test_proof_wanted, test_theory* (21 files), test_proof_refusals_wanted — all already red on the baseline
- Native wax built: hello green with the tree's compiler (13 ✓)
- Compiler packed: yes, wax1-e16b39a398892a29, 5.8M
- Setup: 33 s; run: 64 min (incl. hello)
