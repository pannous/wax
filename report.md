# Cloud landing suite: land-cloud-fiftieth-fifth

## Setup warnings
none

- Branch: land-cloud-fiftieth-fifth, b6128405, "test: areas for the cloud"; first parent c19b6735; origin/main 636d882d
- Areas asked: check, checker_proof, hello, language_proof, library (from the commit's cloud-areas line)
- Areas run: hello, language_proof, checker_proof, check, library (test_hello.sh, test_language_proof.sh, test_checker_proof.sh, test_check.wax, test_library.sh all have results); NOT RUN: none
- Baseline: de771e88 (39 min old), full suite: 6762 ✓, 276 ✗, 22 ⊘ in 504 tests. None of its reds sit in the test files that ran.
- This run: wax tests: 352 ✓, 0 ✗, 0 ⊘ skipped in 7 tests, 5662 s
- NEWLY FAILING: none. NEW lines: none. NEWLY PASSING: 0.
- Native wax: hello green (13 ✓ in 7 s). Compiler packed: yes (wax1-5607067d0f078b7c, 8.0M).
- Setup: 46 s. Run: about 95 min (test_checker_proof.sh took nearly all of it).
