# Cloud landing suite: land-cloud-passed-over-3

## Setup warnings
none

- Branch: land-cloud-passed-over-3, cbb4898 "feature(minor): a call that passes over a nearer function for the library's says so, naming both"; first parent 57b8a5e; origin/main 57b8a5e.
- Areas: from the commit's `cloud-areas:` line (not the whole suite).
- Areas asked: functions functions_calls hello markup math module_types modules overloading raise router rules samples theory_elaborate theory_subtypes use_page
- Areas run: the same 14. All have result files. The samples folder was present and test_samples.sh passed (9 ✓ lines).
- Baseline: 2366a25, 2 hours old (full suite, 6058 ✓, 338 ✗).
- This run: wax tests: 690 ✓, 66 ✗, 3 ⊘ skipped in 26 tests, 2241 s
- Baseline summary: wax tests: 6058 ✓, 338 ✗, 20 ⊘ skipped in 488 tests, 8372 s (whole suite, not comparable in size)

## NEWLY FAILING (2, both in the branch's own new tests)
- wax/test_modules.wax: ✗ a call passing over a used module's function names both and how to call it: got "no\nyes", expected "own_odd.odd(…) calls the nearer\nline 1 of own_odd.wax\nno\nyes"
- wax/test_raise.wax: ✗ a call passing over the program's own function for the library's gets a note: got 0, expected 1

NEW lines (test file not in baseline): none identified.
Newly passing: not counted (the baseline covers the whole suite). The other 64 red lines are also red in the baseline.
Native wax built: yes (hello green, no build errors). Compiler packed: yes (wax1-81ff39693436ba46, 5.1M).
Setup: 35 s. Run: about 37 min.
