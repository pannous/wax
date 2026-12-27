# Cloud landing suite: land-cloud-joined-nineteen

## Setup warnings
none

- Branch: land-cloud-joined-nineteen 9039650 "test: sandbox-run and or-one-type on the next batch"; first parent d75da89; main 46de255
- Areas: from the commit (cloud-areas line)
- Areas asked: check cli_wanted module_types modules native net os packages samples sandbox theory_verify 
- Areas run: the same 11 (test files all have results, none NOT RUN)
- Baseline: 46de255 (50 minutes old) full suite: 6153 ✓, 319 ✗, 22 ⊘ in 493 tests
- This run: 626 ✓, 22 ✗, 6 ⊘ skipped in 15 tests, 1793 s
- Failed files: wax/test_cli_wanted, wax/test_modules, wax/test_theory_verify, wax/test_theory_verify_wanted
- NEWLY FAILING: none (all 22 red lines are in the baseline)
- NEW lines (files absent from baseline): none
- NEWLY PASSING: 1 — "wax --sandbox refuses a process"
- Native wax built: yes (hello green, no build errors); compiler packed: yes (build.tar.xz, 5.7M)
- Samples: ran
- Setup: about 5 min (toolchain+hello); run: 30 min
