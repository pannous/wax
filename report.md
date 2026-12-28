# Cloud landing suite: land-cloud-axioms-said

## Setup warnings
none

- Branch: land-cloud-axioms-said 30f1223 "test: axioms said"; first parent fc1c1bc; main 581bf9b
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: hello verified_build theory_verify theory_verify_wanted certificates law_runs own_promise proof_page proof_wanted modules
- Areas run: same (result files for all 11 test files present; modules_wanted also ran)
- Baseline: d15daec 2 hours ago: 6429 ✓, 288 ✗, 23 ⊘ skipped in 501 tests (whole suite; compared by test name, not limited to the files that ran)
- This run: wax tests: 464 ✓, 34 ✗, 0 ⊘ skipped in 11 tests, 3720 s; failed: test_proof_wanted.wax wax/test_certificates.sh wa
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (wax1-21518bd9a29dfe1c, 7.3M); setup 44 s; run 62 min

## Newly failing (4)
✗ test_certificates.sh exited 137
✗ test_certificates.sh ran to its end
✗ wax verify says the axioms of a built module's laws
✗ wax verify says the axioms of a used file's laws
Details: test_certificates.sh was killed by guarded.sh after 3600 s (exit 137) while running verify.wasm; the two 'wax verify says the axioms' lines (test_verified_build/ test_theory_verify area) got empty output, expected [cubes] [cubes] [cubes].

## NEW lines: none (every failing test file is in the baseline)

## Newly passing: 256 by name (mostly files outside this run's areas, so not meaningful)

## NOT RUN: none
