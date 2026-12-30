# Cloud landing suite: land-cloud-twentyeighth-cast

## Setup warnings
none

Branch: land-cloud-twentyeighth-cast 2db013e0 "test: the reworked missing-cast on the certify stack, both Lean proofs"
First parent: 11e4e7be; main: c0af4027
Areas: from the commit's cloud-areas line (not the whole suite).
Areas asked: any_call_result check checker_proof conversion conversion_page data direct_run_proof_steps dynamic errors functions json json_class language_proof maps_page matching optional_page records samples 
Areas run: all of them (result files under data/wax-tests and data/wax-tests/wax, incl. test_samples.sh, checker_proof, language_proof); NOT RUN: none
Baseline: 609b6e38, 6 hours old: wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 9 (full suite)
This run: wax tests: 925 ✓, 4 ✗, 3 ⊘ skipped in 35 tests, 4768 s

NEWLY FAILING: none (the 4 red lines are all red in the baseline: "effects of a function that can fail name Fail, try removes it", "To square_english a number…", "after to a definition head needs no parentheses", "an English To definition, as to defines")
NEW lines (test file not in baseline): none
NEWLY PASSING: 275 by name, but the baseline holds 281 reds of the whole suite; only the 4 above fall in these areas, so nothing in these areas newly passes.
Native wax built: hello green with the installed/tree toolchain (no build.log errors noted).
Compiler packed: yes (wax1-10ac459d77b6a691, 7.9M)
Setup: 27 s; run: about 80 min (4768 s)
