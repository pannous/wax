# Cloud landing suite: land-cloud-reduce-in-compiler

## Setup warnings
none

- Branch: land-cloud-reduce-in-compiler, 0df60c3, "chore: cloud run of the touched areas"; first parent 5eb398f; main ef27dbc
- Areas: from the commit's cloud-areas line (hello rules typed_rules types types_letter type functions_calls samples data list lists enum matching primitive memory usage proof theory direct_run_proof_steps theory_proof_steps certificates). 66 tests ran; asked-vs-ran compared by result-file names only (all area files present, none missing found).
- Baseline: ae2a9c8 (6 minutes before this check, full suite): 6715 ✓, 275 ✗ in 504 tests
- This run: 1568 ✓, 131 ✗, 3 skipped in 66 tests, 5059 s
- NEWLY FAILING: 0 (by test name). All 131 red names also red in baseline.
- NEW lines (file not in baseline): none seen
- NEWLY PASSING: 2 (a universe never holds itself; levels do not include each other)
- Samples ran (test_samples.sh green, 0 ✗)
- Red files: test_proof_wanted, test_type_wanted, wax/test_proof_refusals_wanted and 20 wax/test_theory*.wax(+_wanted) files, all already red on main
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (wax1-ca6e849df590b857, 7.9M)
- Setup 66 s; run 84 min
