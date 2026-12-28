# Cloud landing suite: land-cloud-capital-constant-type-3

## Setup warnings
none

- Branch: land-cloud-capital-constant-type-3 @ e408428, "test: third trial of the capital constants and bare optionals"; first parent d5c3e02; main f at fetch (origin/main short hash not recorded)
- Areas: from commit (cloud-areas line). Areas asked: constant_page constant_wanted direct_run_proof_steps enum functions hello lambda list lists map_helpers maps_page matching optional overloading rules samples types variable_page. Areas run: all of those (38 tests; result files present for each, incl. samples and hello).
- Baseline: d15daec, 3 hours ago (full suite: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests)
- This run: 909 ✓, 8 ✗, 3 ⊘ skipped in 38 tests, 1906 s (~32 min); failed: test_functions_wanted.wax test_optional_wanted.wax wax/test_overloading_wanted.wax
- NEWLY FAILING: none (all 8 reds already in baseline, compared by test name)
- NEW (file absent from baseline): none found
- NEWLY PASSING: not computed per file (baseline covers whole suite; areas-only run)
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-b4b1fddbfdbc301d, 7.2M)
- Setup: 56 s

Reds (same as baseline): square_english not defined (2), add_to nearest-match, two "gives ø, says int" optional tests, refl/True/none refusals (got no, expected yes).
