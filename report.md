INCOMPLETE: native (test_native.sh not run: nothing under its paths changed since origin/main)

# Landing suite: land-cloud-exact-roots-4

## Setup warnings
none

- Branch: land-cloud-exact-roots-4, dc709d3, "test: the areas that use wax verify"; first parent 46729b3; main eb364f8
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: answers build_identity certificates check direct_run_proof_steps effects language_proof law_runs lean_export native packages roots shared_library soundness subtype_laws theory time_cap 
- Areas run: all asked except native (not run, see above); 46 tests ran
- Baseline: 6899916, 38 minutes old at the time (full suite): wax tests: 6281 ✓, 310 ✗, 23 ⊘ in 500 tests (census failed at a time cap)
- This run: wax tests: 933 ✓, 135 ✗, 3 ⊘ skipped in 46 tests, 5439 s
- NEWLY FAILING: none (0 of the 135 red lines are absent from the baseline)
- NEW lines (test file absent from baseline): none found by name comparison
- NEWLY PASSING: the name comparison lists 173 baseline reds absent here, but the baseline covers 500 tests and this run 46, so most are tests that did not run; not reliable
- Red files: test_effects_wanted, wax/test_effects, test_effects_refusals_wanted, and the wax/test_theory* files (theory, arithmetic, connectives, effects, elaborate, excluded_middle, induction, logic, overloads, prelude_checked, recursors, statements, subtypes, untyped, verify; several with _wanted)
- Native wax built: hello was green with the tree's own compiler (wax1-296bdd1a1d5af651)
- Compiler packed: yes (5.8M)
- Setup: about 362 s including hello; run about 91 min
- Note: I launched the run twice by mistake; the second exited at once because the first held the tree. /tmp/run.txt was truncated, and the summary line above comes from data/wax-tests/summary.txt and the first run's output.
