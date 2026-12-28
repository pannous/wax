# Cloud landing suite: land-cloud-tested-value-held-2

## Setup warnings
none

- Branch: land-cloud-tested-value-held-2, 965b4cd, "chore: cloud areas of tested-value-held"; first parent 336ac72; main 581bf9b
- Areas: cloud-areas line present (areas run, not whole suite). Areas asked: any_call_result conditions_forms direct_run_proof_steps hello law_runs matching matching_lists matching_wanted pattern_matching_page pattern_matching_wanted rules samples subtype subtype_laws subtype_lists_wanted subtype_page subtype_wanted theory_subtypes theory_subtypes_wanted typed_rules 
- Areas run: all asked (23 test files incl. hello); no NOT RUN, samples folder present
- Baseline: d15daec, 2 hours old: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests
- This run: wax tests: 579 ✓, 20 ✗, 3 ⊘ skipped in 23 tests, 1673 s; failed: test_pattern_matching_wanted.wax test_subtype_lis
- NEWLY FAILING: none (20 red lines, all also red in the baseline: test_pattern_matching_wanted, test_subtype_lists_wanted, test_subtype_wanted, test_theory_subtypes, test_theory_subtypes_wanted)
- NEW lines: none
- Newly passing: none identified (note: "test_subtype_wanted.wax: the type of i names the argument before it" reported fixed, green now)
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (wax1-d302a6b008a39c48, 11M)
- Setup 35 s; run about 28 min
