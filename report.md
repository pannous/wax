# Cloud landing suite: land-cloud-head-as-reader-2

## Setup warnings
none

- Branch: land-cloud-head-as-reader-2, d4ba801 "chore: cloud run of wip-head-as on main"; first parent 5b9a6d0; main 00c6397
- Areas: from the commit's `cloud-areas:` line (not the whole suite). Areas asked: 16 (functions functions_page operator_page return_wanted return_page class_page class_wanted as_page fields_wanted charged_page keyword_page markup markup_wanted rules samples direct_run_proof_steps). Areas run: all 16 (21 test files, including wax/test_direct_run_proof_steps and wax/test_samples.sh). Nothing INCOMPLETE, nothing NOT RUN.
- Baseline: main test/results.txt, commit 7293cbc, 3 hours old: `wax tests: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests` (full suite).
- This run: `wax tests: 522 ✓, 16 ✗, 3 ⊘ skipped in 21 tests, 1459 s`; failed: test_class_wanted, test_fields_wanted, test_functions_wanted, test_markup_wanted, test_return_wanted.
- NEWLY FAILING: none. All 15 distinct red test names also fail in the baseline. The 16th red line is a duplicate name (press(page, "+1") twice).
- NEW lines (test files absent from the baseline): none.
- NEWLY PASSING: not determinable per file. The baseline holds all 501 tests and the run only 21, so the comm count of 271 is only the tests not run. The run printed a "fixed, green now" note for two test_return_wanted lines (a union result type with or, in a := definition; either_short(x) as int or text := ...).
- Native wax built: yes (hello green, 13 ✓ in 8 s). Compiler packed: yes, wax1-d8df642910a95f2b, 11M.
- Setup: 44 s. Run: 1469 s (about 24.5 min).
