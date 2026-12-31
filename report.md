# Landing suite: land-cloud-library-identified-cheaper

## Setup warnings
none

Branch: land-cloud-library-identified-cheaper, cdfb097c "chore: cloud run of the touched areas"; first parent e036e9b7; main cf0c6ae4.
Areas: from the commit's cloud-areas line (not the whole suite).
Areas asked: modules charged_page closure_page global_write rules functions_calls numbers samples direct_run_proof_steps language_proof checker_proof theory_verify library standard_library
Areas run: all of them (every asked test file has a result file with ✓/✗ lines); none NOT RUN. Samples folder present.
Baseline: main 705ee453 (5 min old): 6877 ✓, 272 ✗, 23 ⊘ in 508 tests.
This run: wax tests: 975 ✓, 15 ✗, 3 ⊘ skipped in 19 tests, 8359 s; failed: wax/test_modules.wax wax/test_theory_verify.wax wax/test_theory_verify_wanted.wax
Reds: test_modules 1, test_theory_verify 10, test_theory_verify_wanted 4.
NEWLY FAILING (by name vs baseline): none (all 15 reds are also red in main's baseline).
NEW lines (file absent from baseline): none known.
NEWLY PASSING: not determinable per file (baseline lines carry no file); 255 baseline reds were simply not part of this areas run.
Two tests were killed by guarded.sh at their time cap (test_checker_proof / test_language_proof, or lean-based proof tests; two "Killed" lines in run.txt); they still have result files.
Native wax built: yes (hello 13 ✓, 8 s). Compiler packed: yes (wax1-ad56aab6c2ef3bb4, 8.0M). Setup 36 s. Run ~140 min.
