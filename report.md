# Cloud landing suite: land-cloud-fortieth-following

## Setup warnings
none

- Branch: land-cloud-fortieth-following, 9d1aa8e1 "test: the following stack, five branches"; first parent 2debbd34; origin/main ae2a9c8a. (The trigger's head SHA 86f802a was not the branch tip at checkout; 9d1aa8e1 was tested.)
- Areas: from the commit's `cloud-areas:` line (27 areas, 76 test files). Areas asked: certificates class cli collections cron csv diff direct_run_proof_steps enum events format functions hello lambda law_runs lists matching modules native numbers proof_refusals python_wanted router rules samples texts theory . Areas run: all of them, none missing. Samples folder present.
- Baseline: main's test/results.txt, ae2a9c8a, 2 hours old (full suite, 6715 ✓, 275 ✗ in 504 tests).
- This run: wax tests: 2141 ✓, 118 ✗, 6 ⊘ skipped in 76 tests, 5624 s; failed: test_cl
- NEWLY FAILING: 0 (compared by test name). All 118 red names also fail in the baseline. Reds are in the theory/wanted files and class_wanted, functions_wanted, modules, proof_refusals_wanted. test_certificates.sh is listed red and also fails in the baseline.
- NEW lines (files absent from baseline): 0 by name comparison.
- NEWLY PASSING: not separable per file (the result lines carry no file names), so the by-name count of 155 mostly counts baseline reds in test files this areas run did not include. Not listed.
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes, wax1-186a4d9689ebb95c, 7.9M.
- Setup: 47 s. Run: 94 min.
