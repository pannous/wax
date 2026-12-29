# Landing suite report: land-cloud-cascade-one-search

## Setup warnings
none

- Branch: land-cloud-cascade-one-search 6d9737c "refactor: the reader finds where a run of characters ends in one function"
- First parent: b57a7dc; main: 7538b47
- Areas: cloud-areas line present (hello reader operators keys number numbers hex_page hex_wanted string_page string_wanted texts text_row space_page significant_whitespace url path uniscript lists matching errors rules samples library keyword)
- Areas asked: the list above. Areas run: all 39 test files (30 test_*.wax + hello/library/samples scripts and wax/ ones); none NOT RUN, none INCOMPLETE.
- Baseline: d6b0483 (30 minutes old), full suite: 6591 ✓, 281 ✗, 23 ⊘ in 502 tests
- This run: wax tests: 1199 ✓, 12 ✗, 3 ⊘ skipped in 39 tests, 3089 s
- NEWLY FAILING: none (all 12 red lines are also red in the baseline)
- NEW lines (test file absent in baseline): none
- NEWLY PASSING: 0
- Native wax built: yes (hello green); compiler packed: yes (wax1-847fafd8d68b7517, 7.8M)
- Setup: 45 s; run: 51 min

Red lines (all pre-existing): test_errors_wanted, test_keyword_wanted, test_number_wanted, test_string_wanted, wax/test_operators_wanted.
