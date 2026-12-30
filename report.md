# Cloud landing suite: land-cloud-internal-messages-shown-b

## Setup warnings
none

- Branch: land-cloud-internal-messages-shown-b, 3d84c052 "chore: areas for the cloud"; first parent ae548239; origin/main 3f03a706
- Areas: from the commit's `cloud-areas:` line (51 areas, not the whole suite). Areas asked: the 51 in that line; areas run: the same 56 test files ran ("checks of 56 tests"). Nothing found missing.
- Baseline: 59eb03c5, 2 hours old (full suite 6737 ✓, 273 ✗, 23 ⊘ in 504 tests). Only a coarse comparison was possible: baseline lines carry no file name, so names were compared across the whole baseline.
- This run: wax tests: 1172 ✓, 133 ✗, 3 ⊘ skipped in 56 tests, 4626 s (~77 min)
- Failing files (23 of 56): test_optional_wanted, test_proof_wanted, wax/test_proof_refusals_wanted and 20 wax/test_theory* files — all also red in the baseline.

## Newly failing (5, by test name, not in baseline)
- ✗ a proof read out of an assumed value rests on it: got no, expected yes
- ✗ a proof read out of an assumed function's value rests on it: got no, expected yes
- ✗ a proof read out of an assumed value of any type rests on it: got no, expected yes
- ✗ a proof read out of an assumed enum's case rests on it: got no, expected yes
- ✗ a law proved from an assumed function's subtype result rests on that function: got "[]\npick: .../assumed_subtype_result.wax line 1:24: unproven proves a statement, and none is wanted here: write the statement: pick(n: int) as nat := unproven ..." (all in wax/test_theory_verify.wax)

NEW lines (test file not in baseline): none identified.
Newly passing: 2 (a universe never holds itself; levels do not include each other).
Samples folder present (README.md, _ALSO_SEE_TESTS_); samples ran.
Native wax built: yes. Compiler packed: yes (wax1-536e20a48c08c6ef, 7.9M). Setup: ~8 min toolchain.
