# Cloud landing suite: land-cloud-one-result-state

## Setup warnings
none

- Branch: land-cloud-one-result-state, efb6ff7 "refactor: one test says whether a function's result is still open"; first parent 130a468; main 130a468
- Areas: cloud-areas line in the commit (not the whole suite)
- Areas asked: functions_calls functions_returns equality_page laws_wanted nodes matching optional_page proof_wanted proof_page reflection_page rules samples direct_run_proof_steps theory_induction theory_measures theory_effects theory_overloads theory_values theory_nested theory_verify
- Areas run: all of them (27 tests, the asked areas plus their matching_lists / measures / *_wanted siblings); nothing NOT RUN, samples ran (samples folder present)
- Baseline: 6899916, 12 hours ago, "chore: wax full suite 6281 ✓, 310 ✗, 23 ⊘ skipped in 500 tests" (whole-suite baseline, not scoped to the areas)
- This run: wax tests: 720 ✓, 45 ✗, 3 ⊘ skipped in 27 tests, 1955 s
- NEWLY FAILING: none (all 45 red test names are also red in the baseline)
- NEW lines: 0
- NEWLY PASSING: 1: "a proposition implies itself by the function giving its proof" (wax/test_theory_verify.wax)
- Native wax built: yes (hello green, 13 ✓, 9 s)
- Compiler packed: yes (wax1-d7beaba970fc71c6, 5.8M)
- Setup: ~4 min before hello; run: 33 min; whole job 38 min
