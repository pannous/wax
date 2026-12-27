# Cloud landing suite: land-cloud-app-window-alone

## Setup warnings
none

- Branch: land-cloud-app-window-alone, 5c570f8, "chore: cloud run of app-window on main"; first parent e59a421; main 696ca70
- Areas asked: serve dev site app (from the commit's cloud-areas line). Areas run: serve dev site app (test_app, test_app_wanted, test_dev, test_dev_wanted, wax/test_serve, wax/test_site; wax/test_hello also ran). Areas run match asked.
- Baseline: 28cd9d7, 85 minutes old: 6249 ✓, 311 ✗ in 497 tests
- This run: wax tests: 34 ✓, 2 ✗, 0 ⊘ skipped in 6 tests, 1436 s; failed: test_app_wanted.wax wax/test_site.wax
- NEWLY FAILING (by test name, not in baseline): none by name. Judgement:
  - `✗ test_site.wax compiled and ran`: NEW. The baseline has no result file for wax/test_site. The body shows "wax dev never said serving:" (the check took 775 s, which probably hit the CPU cap). The run flagged it as red and not in test/reds.txt.
  - `✗ a check line's steps are done and the page's text compared: got no C function objc_autoreleasePoolPush in this executable or the libraries it links (objc), expected it runs` (test_app_wanted): test_app_wanted is in the baseline's failed list, so it is an old red. It needs the Mac's objc, so it cannot pass on Linux.
- NEW lines: 1 (wax/test_site.wax)
- NEWLY PASSING: 0
- Native wax built: hello was green; the log has no build-error note.
- Compiler packed: yes, /tmp/build.tar.xz (5.7M, wax1-4e3631ab4983879b)
- Setup: 33 s. Run: about 24 min (1436 s). job-slot.sh warned that slots were held for 600 s.
- NOT RUN: none
