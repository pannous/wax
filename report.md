# Cloud landing suite: land-cloud-stored-field

## Setup warnings
none

- Branch: land-cloud-stored-field, 6a708684 "chore: cloud run of stored-instance-field on main"; first parent c18a5388; main d9f45f19
- Areas: cloud-areas line present (not the whole suite)
- Areas asked: class_init class_page class_wanted class_written fields_wanted functions_calls generic_fields json_class lambda_page language_proof checker_proof mutable_page property_page property_wanted rules samples signal_wanted signals storage storage_wanted tables
- Areas run: all 21 asked (the proof and samples tests are .sh files, results under data/wax-tests/wax/). Nothing INCOMPLETE; samples folder present, so it ran (1 sample skipped: needs SDL3).
- Baseline: d9f45f19, 2 hours old: "wax full suite 6822 ✓, 272 ✗, 23 ⊘ in 505 tests"
- This run: wax tests: 457 ✓, 4 ✗, 3 ⊘ skipped in 22 tests, 5628 s (failed: test_class_wanted.wax test_fields_wanted.wax)
- NEWLY FAILING: none (all 4 red lines are red in the baseline too):
  - ✗ an instance built by position reads by position: got line 5:68: no # takes (Spot, int); the nearest:, expected it compiles
  - ✗ a field given a value declares its default: got line 7:53: no Animal takes (); the nearest:, expected it compiles
  - ✗ class Animal { name: "?" }: got the emitter has no value layout for the type ?, expected it compiles
  - ✗ class aged { age as int }: got line 4:18: a class member is a field, `name: type` ...: class aged { age as int }, expected it compiles
- NEW lines (test file absent from baseline): 0
- NEWLY PASSING: 0
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-109d830a12c585d4, 8.0M)
- Setup: 40 s toolchain; run 94 min (checker_proof alone 3957 s)
