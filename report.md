# Cloud landing suite: land-cloud-app-window-events

## Setup warnings
none

- Branch: land-cloud-app-window-events a0137e1 "chore: cloud run of app-window on main"; first parent cd7c4e5; origin/main f386dc2
- Areas: cloud-areas line present — modules markup markup_wanted app app_wanted serve site dev dev_wanted web_wanted events signals keys samples
- Areas asked: as above; Areas run: all 15 test files (test_app, app_wanted, dev, dev_wanted, events, keys, markup, markup_wanted, signals, modules, modules_wanted, samples, serve, site, web_wanted). Nothing missing, nothing NOT RUN. Samples folder present.
- Baseline: 28cd9d7, 3 hours old: "6249 ✓, 311 ✗ in 497 tests, 7329 s" (whole suite)
- This run: wax tests: 256 ✓, 7 ✗, 3 ⊘ skipped in 15 tests, 2006 s; failed: test_app_wanted.wax test_markup_wanted.wax wax/test_modules.wax
- NEWLY FAILING: none (all 7 red lines are already red in the baseline, by test name)
- NEW lines (files absent from baseline): none
- Newly passing: not computed (baseline holds the whole suite; this run covers 15 files only; no red baseline line of a run file went green that could be told apart)
- Red lines (7):
  - a check line's steps are done and the page's text compared: got no C function objc_autoreleasePoolPush in this executable or the libraries it links (objc), expected it runs
  - a compiled module and the program using it share the values of a file both use: got "0", expected "2"
  - a handler writes a signal and the page shows it: got nothing defines page… (line 31:74)
  - attributes are named arguments: got no a has parameters of these names
  - page = html(title: "Counter") {: got no html has parameters of these names
  - press(page, "+1") (two lines, 29:7 and 30:7): nothing defines page
- Native wax built: yes (hello green, 8 s). Compiler packed: yes (wax1-668c543569071970, 5.7M)
- Setup: 28 s; run: ~33.5 minutes (2006 s)
