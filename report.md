# Landing suite: land-cloud-shell-names-escaped

## Setup warnings
none

- Branch: land-cloud-shell-names-escaped, 348186d, "fix: a file's name is never read by the shell wax starts its tools with"
- First parent: 6899916; origin/main: 6899916
- Areas: cloud-areas line present (not whole suite)
- Areas asked: app certificates cli cli_wanted debug dev guardrails hello packages samples site theory_verify 
- Areas run: hello cli cli_wanted certificates guardrails packages theory_verify samples app site dev debug (all have result files; NOT RUN: none; samples folder present)
- Baseline: 6899916, 10 hours ago, full suite: 6281 ✓, 310 ✗ (main's results.txt)
- This run: wax tests: 354 ✓, 28 ✗, 3 ⊘ skipped in 16 tests, 3110 s; failed: test_app_wanted.wax wax/test_cli_wanted.wax wax/test_guardrails.wax wax/test_theory_verify.wax wax/test_theory_verify_wanted.wax
- NEWLY FAILING: none (compared by test name, all 28 red lines also red in baseline)
- NEW lines (files absent from baseline): none
- Newly passing: not meaningful for an areas run (baseline holds the whole suite; the 280 comm-only lines are tests of areas not run)
- Native wax built: hello passed in 9 s with the tree's build (no build.log errors noted)
- Compiler packed: yes (wax1-c78371ac172741da, 5.8M)
- Setup: 36 s; run: ~52 min
