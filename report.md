# Cloud landing suite: land-cloud-proved-build-silent

## Setup warnings
none

- Branch: land-cloud-proved-build-silent e67328a "fix: wax proved and wax verify build a program that reads a value of the library"
- First parent: 0491911; main: 336ac72
- Areas: from commit line (cloud-areas)
- Areas asked: certificates check cli direct_run_proof_steps hello samples theory_verify
- Areas run: same (all have result files; hello also run as dependency)
- Baseline: d15daec (4 hours ago) 6429 ✓, 288 ✗, 23 ⊘ in 501 tests (full suite)
- This run: 396 ✓, 20 ✗, 3 ⊘ skipped in 11 tests, 2971 s (~50 min)
- Failed files: wax/test_cli_wanted.wax wax/test_theory_verify.wax wax/test_theory_verify_wanted.wax
- NEWLY FAILING: none (all 20 ✗ are also red in the baseline)
- NEW lines (file not in baseline): none
- NEWLY PASSING in these areas: none by test name; the run notes wax/test_theory_verify.wax "a proposition implies itself by the function giving its proof" is fixed, green now (test/wax/run.sh --known records it in test/reds.txt)
- Native wax built: yes (tree compiler built; hello green 13 ✓)
- Compiler packed: yes (wax1-8904c48bc0fa82b0, 7.3M)
- Setup: ~31 s
- NOT RUN: none
