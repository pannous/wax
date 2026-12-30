# Cloud landing suite: land-cloud-options-taken-out
## Setup warnings
none

- Branch: land-cloud-options-taken-out 4494ba30 "refactor: an option taken leaves the words it was given among, so no caller carries the rest along"; first parent 2e4c9412; main 2e4c9412
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: answers certificates hello law_runs native proof_page theory_verify time_cap usage verified_build 
- Areas run: all ten asked (answers certificates hello law_runs native proof_page theory_verify time_cap usage verified_build); none missing, NOT RUN: none
- Baseline: 3813c600, 5 hours old (full suite 6663 ✓, 275 ✗, 23 ⊘ in 503 tests)
- This run: wax tests: 610 ✓, 14 ✗, 3 ⊘ skipped in 11 tests, 2819 s
- NEWLY FAILING: none (all 14 red lines, in test_theory_verify.wax and test_theory_verify_wanted.wax, are also red in the baseline)
- NEW lines (test files absent from baseline): none
- Newly passing: none found among the files that ran (the baseline-only count of 259 is the files not run)
- Native wax built: yes (the tree's compiler wax1-4b531763bdcfa931 built; hello green, 13 ✓)
- Compiler packed: yes (7.7M)
- Setup: 29 s; run: about 47 minutes
- Note: job-slot.sh waited 600 s once on slots held by answers/verify; one test was killed by guarded.sh (line 307 'Killed'); the run went on.
