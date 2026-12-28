# Landing suite: land-cloud-library-words-moved

## Setup warnings
none

- Branch: land-cloud-library-words-moved, e8732b5 "chore: whole suite of library-words-moved"; first parent 98c2f88; main 6899916
- Areas asked: (none; no cloud-areas line) — whole suite. Areas run: whole suite (500 tests). Samples ran (test_samples.sh ✓).
- Baseline: 6899916, 14 hours ago (main's test/results.txt)
- This run: wax tests: 6347 ✓, 302 ✗, 23 ⊘ skipped in 500 tests, 9879 s
- Baseline: wax tests: 6281 ✓, 310 ✗, 23 ⊘ skipped in 500 tests, 21541 s
- NEWLY FAILING: 0
- NEW lines (test files the baseline lacks): 0
- NEWLY PASSING: 8 (all):
  ✗ an endless loop ends at the cap, what it printed out
  ✗ samples/graphics/ez_forest.wax prints its kept text
  ✗ test_certificates.sh exited 137
  ✗ test_certificates.sh ran to its end
  ✗ test_language_proof.sh exited 137
  ✗ test_language_proof.sh ran to its end
  ✗ test_serve.wax compiled and ran
  ✗ test_theory_verify.wax compiled and ran
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-36b1eb105f669ced, 5.8M).
- Setup: 43 s. Run: ~166 min (9929 s). Some tests were killed by the guard (Killed lines in run.txt).
- Run summary also lists fixed-green vs test/reds.txt: test_subtype_wanted.wax, wax/test_playground.sh, wax/test_proof_refusals_wanted.wax.
