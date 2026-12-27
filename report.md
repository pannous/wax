# Cloud landing suite: land-cloud-joined-eighteen

## Setup warnings
none

- Branch: land-cloud-joined-eighteen, 468498a "test: or-one-type on the next batch and the new seed"
- First parent: 34f5692; main: 46de255
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: check direct_run_proof_steps dynamic functions_calls language_proof proof_refusals_wanted proposition_refusals_wanted rules samples theory theory_arithmetic theory_elaborate theory_verify theory_verify_wanted 
- Areas run: all asked (40 test files)
- Baseline: 9358cf3, 15 minutes old (hourly full suite): wax tests: 6170 ✓, 327 ✗, 22 ⊘ skipped in 494 tests, 6842 s; failed: test_
- This run: wax tests: 906 ✓, 125 ✗, 3 ⊘ skipped in 40 tests, 4322 s; failed: wax/test_proof_refusals_wanted.wax wax/test_prop
- Newly failing: none (125 red lines, all also red in the baseline by test name)
- NEW lines (files absent from baseline): none
- Newly passing: 0 (2 theory_elaborate tests reported "fixed, green now" by run.sh --known)
- NOT RUN: none; samples ran (sound_kick_samples skipped: needs SDL3)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-4b9d77bb8dbf197f, 7.5M)
- Setup: 33 s; run: about 72 minutes
