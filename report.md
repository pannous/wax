# Cloud landing suite: land-cloud-verify-names-user-line-2

## Setup warnings
none

- Branch: land-cloud-verify-names-user-line-2, 7811168, "test: verify lists each check at the program's own line"
- First parent: abd768d; main: ee3091e
- Areas: cloud-areas line present (not the whole suite)
- Areas asked: check dynamic law_runs laws_page proof_page proof_wanted samples subtype_page theory_statements theory_subtypes theory_verify type_wanted 
- Areas run: all of them (18 test files incl. *_wanted variants; samples ran, 9 lines, to its end)
- Baseline: ee3091e, 63 minutes old (full suite: 6444 ✓, 289 ✗, 23 skipped)
- This run: wax tests: 652 ✓, 57 ✗, 3 ⊘ skipped in 18 tests, 2121 s; failed: test_proo
- NEWLY FAILING: none (all 57 red lines are also red in the baseline, compared by name)
- NEW lines: none
- NEWLY PASSING: 0 by name; run.sh reports "wax/test_theory_verify.wax: a proposition implies itself by the function giving its proof" fixed, green now
- Native wax built: yes (hello green, 13 ✓, 8 s)
- Compiler packed: yes (wax1-7ea77d16641851be, 7.2M)
- Setup: 42 s; run: about 35 minutes (2121 s)
