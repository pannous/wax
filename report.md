# Cloud landing suite: land-cloud-app-window-landed

## Setup warnings
none

- Branch: land-cloud-app-window-landed, 55c3a01, "chore: cloud run of app-window on main"
- First parent / main hash: could not be resolved (git rev-parse of HEAD^1 failed: shallow clone; origin/main was 696ca70 at run time)
- Areas: from the commit (cloud-areas line), not the whole suite
- Areas asked: app app_wanted apps dev dev_wanted events keys markup markup_wanted serve signals site timers timers_wanted web_wanted
- Areas run: the same 15 test files (all have result files; no NOT RUN)
- Baseline: 28cd9d7, 49 minutes old, "6249 ✓, 311 ✗ in 497 tests" (areas compared only for the files that ran)
- This run: wax tests: 152 ✓, 6 ✗, 0 ⊘ skipped in 15 tests, 1499 s
- NEWLY FAILING: none
- NEW lines (test files absent from baseline): none
- NEWLY PASSING: 0 of the compared files
- Red (all old; both failing files are *_wanted and red in the baseline): test_app_wanted (4 lines: html/press/page), test_markup_wanted (2 lines incl. objc_autoreleasePoolPush missing on Linux)
- Native wax built: not noted as failing (hello green)
- Compiler packed: yes (wax1-8c9308ad25b7b09d, 5.7M)
- Setup: 30 s; run: about 25 minutes
