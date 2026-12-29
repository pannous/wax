# Landing suite: land-cloud-verify-names-user-line-3

## Setup warnings
none

- Branch: land-cloud-verify-names-user-line-3, 9ee785f "test: a language check is listed at the program's call"; first parent 3d576e8; main ee3091e
- Areas: cloud-areas line (asked == run): check dynamic law_runs laws_page proof_page proof_wanted samples subtype_page theory_statements theory_subtypes theory_verify type_wanted
- Areas asked: same as run; nothing NOT RUN; samples ran (test_samples.sh green)
- Run: wax tests: 651 ✓, 57 ✗, 3 ⊘ skipped in 18 tests, 2126 s
- Baseline (ee3091e, 3 hours old, full suite): 6444 ✓, 289 ✗, 23 ⊘ in 501 tests
- NEWLY FAILING: none (all 57 red lines are also red in the baseline)
- NEW lines: none
- Newly passing: none identifiable by name for these files (all 57 reds match baseline); the run noted 'wax/test_theory_verify.wax: a proposition implies itself by the function giving its proof' as fixed, green now
- Native wax built: hello green on the tree's compiler (no build errors noted)
- Compiler packed: yes (wax1-41fd81ad9b6bd040, 7.2M)
- Setup 34 s (toolchain), run 35.4 min
