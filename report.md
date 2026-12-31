# Cloud landing suite: land-cloud-fiftyfirst-sixth

## Setup warnings
none

- Branch: land-cloud-fiftyfirst-sixth 44370ce6 "test: areas for the cloud"; first parent c9b5a9ab; main e02caede
- Areas: from the commit's cloud-areas line. Areas asked: hello samples generic_fields conversion json_class markup signals check. Areas run: the same (result files for all present).
- Baseline: e02caede, 53 minutes old: 6762 ✓, 276 ✗ in 504 tests (full suite)
- This run: wax tests: 316 ✓, 5 ✗, 3 ⊘ skipped in 12 tests, 1690 s; failed: test_markup_wanted.wax
- NEWLY FAILING: none (all 5 red lines, in test_markup_wanted.wax, are also red in the baseline by test name)
- NEW lines: none
- Newly passing: none determinable for these areas (the baseline holds other files' reds; test_markup_wanted reds unchanged)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-239d22777401d0dd, 8.0M)
- Setup: 338 s (toolchain to run start); run: 28 min
- samples folder present.

Reds (all in baseline):
✗ a handler writes a signal and the page shows it: got line 31:74: nothing defines page, neither the program nor the library; did you mean Page?: check("a handler writes a signal and the page shows it", to_html(element(page, " …, expected it compiles
✗ attributes are named arguments: got line 13:49: no a has parameters of these names:, expected it compiles
✗ page = html(title: "Counter") {: got line 25:8: no html has parameters of these names:, expected it compiles
✗ press(page, "+1"): got line 29:7: nothing defines page, neither the program nor the library; did you mean Page?: press(page, "+1"), expected it compiles
✗ press(page, "+1"): got line 30:7: nothing defines page, neither the program nor the library; did you mean Page?: press(page, "+1"), expected it compiles
