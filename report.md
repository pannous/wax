# Cloud landing suite: land-cloud-joined-twentyone

## Setup warnings
none

- Branch: land-cloud-joined-twentyone, 927185f "test: standard-word-whole, own-certificate-stale and members-after-dot on the rename and the sandbox fix"
- First parent: 0c5e185; main: 505f0d9
- Note: land-cloud-members-samples was first picked, but its cloud-claim already existed (another run claimed it concurrently), so this run took the next branch.
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: answers certificates check direct_run_proof_steps dynamic events exact frames functions_calls hello keys law_runs markup modules native number_page raise reflection reflection_dir rules samples sandbox signals theory_arithmetic theory_elaborate theory_verify 
- Areas run: all asked areas have result files (36 test files); none NOT RUN, samples folder present (samples ran).
- Baseline: 505f0d9 (2 hours old) wax tests: 6220 ✓, 320 ✗, 22 ⊘ in 497 tests
- This run: wax tests: 1248 ✓, 66 ✗, 6 ⊘ skipped in 36 tests, 6068 s
- NEWLY FAILING (by test name vs baseline): none. All 66 red lines are also red in the baseline.
- NEW lines (test file absent from baseline): none found.
- Red by file: test_theory_elaborate 34, test_theory_verify 16, test_markup_wanted 5, test_theory_elaborate_wanted 4, test_theory_verify_wanted 4, test_modules 1, test_theory_arithmetic 1, test_reflection_wanted 1.
- Newly passing: not determined (the baseline results carry no file marks, so an areas run cannot be compared by file).
- Native wax built: yes (hello green in 9 s); compiler packed: yes (wax1-1860b452f00a0680, 5.7M)
- Setup: 39 s; run: about 101 minutes (6068 s)
