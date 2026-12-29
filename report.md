# Cloud landing suite: land-cloud-library-type-two-modules-2

## Setup warnings
none

- Branch: land-cloud-library-type-two-modules-2, 22d4e37 "chore: cloud run of library-type-two-modules on main"; first parent eebebcf; main bad3e8e
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: samples markup markup_wanted module_types modules use_page html xml units site class_page direct_run_proof_steps conversion_page guardrails playground
- Areas run: all of them (result files present for each; extra: units_wanted, modules_wanted, hello). NOT RUN: none
- Baseline: ee3091e (20 min old) `wax tests: 6444 ✓, 289 ✗, 23 ⊘ in 501 tests` (whole suite)
- This run: `wax tests: 325 ✓, 13 ✗, 4 ⊘ skipped in 17 tests, 1539 s; failed: test_markup_wanted.wax wax/test_guardrails.wax wax/test_modules.wax`
- NEWLY FAILING: none (all 12 distinct red names are also red in the baseline). NEW lines: 0.
- Newly passing: none found among the files run (test/wax/run.sh also reports wax/test_playground.sh "the page loads" as fixed, green now).
- run.sh flags `wax/test_guardrails.wax: emit-infers-type` as a regression (red, not in test/reds.txt); it is red on main's baseline too.
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-282d81390583da56, 7.2M).
- Setup: ~35 s toolchain, hello 7 s; run 25.6 min (a first run was started, its output file was overwritten by an accidental second launch which exited at once; the first run finished and its summary is the one above).
