INCOMPLETE: laws (no test_laws result file), native (skipped by run.sh: unchanged paths)

# Cloud landing suite: land-cloud-remainder-at-once-5

## Setup warnings
none

- Branch: land-cloud-remainder-at-once-5, 989e9b7 "fix: ÷ asks whether the remainder is negative, as % does, so arithmetic proves a == a % b + a ÷ b * b"
- First parent: 8db0811; origin/main: 449507e
- Areas: from the commit's cloud-areas line (40 areas), not the whole suite
- Areas asked: certificates checker_proof direct_run_proof_steps functions_calls int_page intervals language_proof law_runs laws laws_page loops math native number_page numbers operator_page operators proof_page rules samples subtype_laws theory theory_arithmetic theory_connectives theory_effects theory_elaborate theory_induction theory_logic theory_measures theory_nested theory_overloads theory_prelude_checked theory_prelude_numbers theory_proof_steps theory_statements theory_subtypes theory_untyped theory_values theory_verify verified_build 
- Areas run: all but `laws` (no test_laws result file; only test_laws_wanted ran) and `native` (the run printed: test_native.sh not run, nothing under its paths changed since origin/main)
- NOT RUN: laws (test_laws.*), native (test_native.sh)
- Baseline: e5305cb, 2 hours old: "6539 ✓, 287 ✗ in 502 tests ... at 449507e"
- This run: wax tests: 1234 ✓, 118 ✗, 3 ⊘ skipped in 53 tests, 11070 s
- Hello: green (13 ✓). Native wax built: yes (no build.log errors). Compiler packed: yes (7.8M).
- Setup: setup=41s. Run: ~185 min (11070 s of test time).

## Newly failing (1)
✗ samples/graphics/ez_forest.wax prints its kept text
→ full line: ✗ samples/graphics/ez_forest.wax prints its kept text: got <  --- status 124, said: , expected (a timeout, status 124; test_samples.sh took 2549 s in this slow sandbox, so this is probably load, not the change).

## NEW lines (test files not in the baseline): none found by name comparison.

## Newly passing
The raw count is 168, but the baseline holds every test file and this run only 53, so the count is not meaningful. Reds the baseline has in files that did not run (e.g. 'True has its proof') show up as 'passing'. A per-file comparison was not possible: results lines carry no file name.

Most reds here (118 ✗) are the same theory/*_wanted tests the baseline already has red.
