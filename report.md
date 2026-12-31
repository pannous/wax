# Landing suite: land-cloud-optional-refusal-hint

## Setup warnings
none

- Branch: land-cloud-optional-refusal-hint, ab5fca09, "chore: areas for the cloud"; first parent b4bd8835; main 33d6f79f
- Areas: from the commit's cloud-areas line (hello check types types_own optional_page optional_wanted functions_calls functions_page functions_library subtype_page rules samples). Areas asked = areas run (16 test files, all with results). Samples folder present.
- Baseline: e02caede, 10 minutes old (full suite 6762 ✓, 276 ✗ in 504 tests)
- This run: wax tests: 562 ✓, 2 ✗, 3 ⊘ skipped in 16 tests, 2410 s; failed: test_optional_wanted.wax
- NEWLY FAILING: none (both red lines are also red in the baseline: "a plain result type that can answer ø is read as optional, with a warning" and its `def half` compile line)
- NEW lines (files absent from baseline): none
- NEWLY PASSING (within the files that ran): 3, red in baseline and not now: "an any's value as an optional subtype is the value"; "ø where an optional value is wanted is the value missing"; "an optional type as a call's last argument"
- Native wax built: yes (tree's compiler built from seed). Compiler packed: yes (wax1-7c66d6a394d441f5, 8.0M)
- Setup 62 s; run 40 min
