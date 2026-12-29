# Cloud landing suite: land-cloud-hint-reading-as-written

## Setup warnings
none

- Branch: land-cloud-hint-reading-as-written, ff0f609, "test: hint reading as written"; first parent 125c9b1; main 19d68bc
- Areas: from commit line `cloud-areas:` (hello operators functions functions_calls rules as_page samples theory)
- Areas asked: hello operators functions functions_calls rules as_page samples theory
- Areas run: the same (42 test files; every one has a result file)
- Baseline: e5305cb, 2 hours old (full suite 6539 ✓, 287 ✗ in 502 tests)
- Summary: wax tests: 1029 ✓, 121 ✗, 3 ⊘ skipped in 42 tests, 3438 s
- Baseline summary: 6539 ✓, 287 ✗, 23 ⊘ in 502 tests
- NEWLY FAILING: none (121 red test names, all already red in baseline, mostly *_wanted and theory files)
- NEW lines (files absent from baseline): none
- Newly passing: 3 — a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other
- Run's own note: "regressions, red and not in test/reds.txt": wax/test_functions.wax: a function that gives nothing is no map's, at the user's line (got [no, yes], expected [yes, yes]); also red in baseline. "fixed, green now": test_theory.wax "the axioms a law rests on", test_theory_verify.wax "a proposition implies itself by the function giving its proof".
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-2ac09a69cb8e4042, 7.8M)
- Setup: about 3946s total incl. hello and run (run 3438 s ≈ 57 min)
