# Landing suite: land-cloud-included-operators

## Setup warnings
none

- Branch: land-cloud-included-operators d845d50 "fix: an included file's operators, aliases and rules are known where it is included, as if written there"
- First parent: 6899916; origin/main: 6899916
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all.
- Baseline: 6899916 (14 hours ago, a full-suite run whose census failed)
- This run: wax tests: 6347 ✓, 302 ✗, 23 ⊘ skipped in 500 tests, 8941 s; fai
- Baseline: wax tests: 6281 ✓, 310 ✗, 23 ⊘ skipped in 500 tests, 21541 s; fa
- NEWLY FAILING: 0
- NEW lines (files absent from the baseline): none found
- NEWLY PASSING: 8 (names of red lines gone)
✗ an endless loop ends at the cap, what it printed out
✗ samples/graphics/ez_forest.wax prints its kept text
✗ test_certificates.sh exited 137
✗ test_certificates.sh ran to its end
✗ test_language_proof.sh exited 137
✗ test_language_proof.sh ran to its end
✗ test_serve.wax compiled and ran
✗ test_theory_verify.wax compiled and ran
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-e174fe8f08d163b8, 5.8M).
- Setup: 27 s. Run: about 149 min (8941 s).
- NOT RUN: not checked precisely (result files are not laid out one per test file); the run said 500 tests ran.
