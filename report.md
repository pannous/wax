# Cloud landing suite: land-cloud-tested-value-held

## Setup warnings
none

- Branch: land-cloud-tested-value-held, 8969f7e, "fix: a tested value is held only where its test reads it twice"
- First parent: 581bf9b; origin/main: 581bf9b
- Areas: from the commit's `cloud-areas:` line (hello subtype subtype_page subtype_wanted subtype_lists_wanted subtype_laws theory_subtypes theory_subtypes_wanted matching matching_lists matching_wanted pattern_matching_page pattern_matching_wanted rules typed_rules conditions_forms any_call_result law_runs)
- Areas asked: same list. Areas run: all of them; nothing under NOT RUN, no INCOMPLETE.
- Baseline: d15daec (83 minutes old) "wax full suite 6429 ✓, 288 ✗, 23 ⊘ skipped in 501 tests"
- This run: wax tests: 563 ✓, 20 ✗, 0 ⊘ skipped in 21 tests, 1058 s
- NEWLY FAILING: none (all 20 red lines are also red in the baseline, compared by test name)
- NEW lines (files the baseline lacks): none
- NEWLY PASSING: 0 (restricted to the tests that ran)
- Red files: test_pattern_matching_wanted, test_subtype_lists_wanted, wax/test_subtype_wanted, wax/test_theory_subtypes, wax/test_theory_subtypes_wanted
- Run output also notes: "test_subtype_wanted.wax: the type of i names the argument before it" is fixed, green now (test/wax/run.sh --known records it in test/reds.txt)
- Hello: green (13 ✓, 12 s). Compiler packed: yes (7.2M, wax1-19b611a37c9c95de). Native wax build: no build failure noted.
- Setup seconds: not measured. Run: about 18 minutes.
