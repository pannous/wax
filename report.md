# Landing suite: land-cloud-missing-cast-2

## Setup warnings
none

Result: CLEAN. No newly failing lines, 0 ✗.

- Branch: land-cloud-missing-cast-2, 10b6ab81, "test: the cast fix with the checker's proof"
- First parent: 9839526c; origin/main: 0e0eba41
- Areas: from the commit's `cloud-areas:` line
- Areas asked: checker_proof, direct_run_proof_steps, dynamic, language_proof, samples
- Areas run: checker_proof, direct_run_proof_steps, dynamic (test_dynamic, test_dynamic_wanted), language_proof, samples. test_hello also ran, as the setup check. Nothing under NOT RUN.
- Samples folder present. test_samples.sh: 3 skipped (the wgpu-native library is missing).
- Baseline: main's test/results.txt, commit 988b4ea5, 5 hours old
- Summary this run: wax tests: 126 ✓, 0 ✗, 3 ⊘ skipped in 6 tests, 6265 s
- Summary baseline (whole suite): 6620 ✓, 281 ✗, 23 ⊘ in 502 tests, 9801 s
- NEWLY FAILING: none
- NEW failing lines: 0
- NEWLY PASSING: none (this run has no ✗ lines, and the baseline's reds are in test files outside the areas asked)
- Native wax built: yes. Hello passed with 13 ✓ in 9 s.
- Compiler packed: yes (/tmp/build.tar.xz, 7.9M)
- Setup: about 44 s
- Run: about 104 min. Most of it was test_checker_proof's Lean builds, about 78 min.
