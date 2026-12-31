# Cloud landing suite: land-cloud-carried-files-5

## Setup warnings
none

- Branch: land-cloud-carried-files-5, b3022cba "perf: a file the types module carries is used as carried, never compiled a second time from its source"; first parent 76d0bc9a; main ff2464e2
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: native events signals markup
- Areas run: native (test_native.sh), events, signals, markup (test_markup, test_markup_wanted); hello also ran as the check. Nothing missing, NOT RUN: none.
- Baseline: e02caede, 46 minutes old (full suite 6762 ✓, 276 ✗ in 504 tests)
- This run: wax tests: 284 ✓, 5 ✗, 3 ⊘ skipped in 5 tests, 1056 s; failed: test_markup_wanted.wax
- NEWLY FAILING: none (all 5 red lines are also red in the baseline: "a handler writes a signal and the page shows it", "attributes are named arguments", "page = html(title: \"Counter\") {", two "press(page, \"+1\")")
- NEW lines: none
- NEWLY PASSING: not isolable per file for an areas run (baseline lines carry no file)
- Native wax built: the installed/tree wax built, hello green (13 ✓)
- Compiler packed: yes (wax1-24a9d3218328e5b8, 8.0M)
- Setup: 42 s; run: about 18 minutes
- Note: the first-newest branch land-cloud-fiftyfirst-sixth and the triggering branch land-cloud-map-as-generic-3 were already claimed by other runs; this run took the first free one.
