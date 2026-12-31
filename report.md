# Cloud landing suite: land-cloud-sum-any

## Setup warnings
none

- Branch: land-cloud-sum-any, 8b57bbe0, "chore: cloud run of sum-of-any on main"; first parent: unavailable (deepen fetch failed: "Needed a single revision"); origin/main 7c0b2b66
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: json json_class lists lists_page list lists_wanted units unit_page units_wanted unit_wanted functions_calls rules samples data money exact language_proof direct_run_proof_steps
- Areas run: all of them (every asked area has a result file with ✓/✗ lines; test_samples.sh ran with the samples folder present). NOT RUN: none
- Baseline: main test/results.txt at 1ed4849b (22 minutes old): 6855 ✓, 275 ✗ in 508 tests
- This run: 679 ✓, 2 ✗, 3 ⊘ skipped in 23 tests, 1675 s
- NEWLY FAILING: none (both red lines, in wax/test_direct_run_proof_steps.wax, are also red in the baseline by name; the runner lists them as not in test/reds.txt):
  - ✗ an enum's parameter p is its own, not the p of a library: got "…types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f…
  - ✗ a proposition with a witness stands beside a page's markup: got "…types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it: f…
- NEW lines: 0
- NEWLY PASSING: 271 baseline reds not in this run (test files not run, not real passes)
- Native wax built: yes (hello green in 8 s); compiler packed: yes (wax1-17f4d10bce133d30, 8.0M)
- Setup 32 s; run about 28 min
