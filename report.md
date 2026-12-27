# Cloud landing suite: land-cloud-joined-thirtytwo

## Setup warnings
none

- Branch: land-cloud-joined-thirtytwo 428d186 "chore: cloud run of the page window with thirteen other changes"; first parent 059381f; origin/main f386dc2
- Areas (from the commit's cloud-areas line): app app_wanted serve site dev dev_wanted events signals keys markup markup_wanted web_wanted timers cli samples
- Areas asked: app app_wanted cli dev dev_wanted events keys markup markup_wanted samples serve signals site timers web_wanted 
- Areas run: all of them (hello ran as well)
- Baseline: main test/results.txt 28cd9d7, 3 hours old: 6249 ✓, 311 ✗ in 497 tests (whole suite)
- This run: 197 ✓, 7 ✗, 3 ⊘ skipped in 18 tests, 1930 s; failed: test_app_wanted.wax test_markup_wanted.wax wax/test_cli_wanted.wax
- NEWLY FAILING: none (all 7 red lines are in the baseline)
- NEW lines (file absent from baseline): none
- Newly passing: not computed (areas run; the baseline holds red lines of files not run)
- Red lines (first 300 chars):
  ✗ a check line's steps are done and the page's text compared: got no C function objc_autoreleasePoolPush in this executable or the libraries it links (objc), expected it runs
  ✗ a handler writes a signal and the page shows it: got line 31:74: nothing defines page, neither the program nor the library; did you mean Page?: check("a handler writes a signal and the page shows it", to_html(element(page, " …, expected it compiles
  ✗ an error in the debug build mode names its file and line: got no, expected yes
  ✗ attributes are named arguments: got line 13:49: no a has parameters of these names:, expected it compiles
  ✗ page = html(title: "Counter") {: got line 25:8: no html has parameters of these names:, expected it compiles
  ✗ press(page, "+1"): got line 29:7: nothing defines page, neither the program nor the library; did you mean Page?: press(page, "+1"), expected it compiles
  ✗ press(page, "+1"): got line 30:7: nothing defines page, neither the program nor the library; did you mean Page?: press(page, "+1"), expected it compiles
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-1eb926d0b2be60cf, 5.8M)
- Setup: 50 s; run: about 32 min
