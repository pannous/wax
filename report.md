INCOMPLETE: native (test_native.sh skipped by run.sh itself: nothing under its watched paths changed since origin/main)

# wax landing suite (cloud): land-cloud-exports-reached

## Setup warnings
none

- Branch: land-cloud-exports-reached, a1f2934, "test: wax verify types what a used module exports only where a law reaches it"
- First parent: 5336d1b; origin/main: e02caed
- Areas: cloud-areas line present (not the whole suite)
- Areas asked: answers certificates check hello law_runs lean_export library native proof subtype_laws theory verified_build
- Areas run: all of those except native
- NOT RUN: test_native.sh (see above)
- Baseline: de771e8, 69 minutes old (full suite 6762 ✓, 276 ✗ in 504 tests)
- This run: wax tests: 1084 ✓, 125 ✗, 0 ⊘ skipped in 42 tests, 6314 s
- Newly failing: 0 (by test name, all 125 red lines are also red in the baseline). They sit in test_proof_wanted, test_proof_refusals_wanted and the test_theory* files.
- NEW lines (test file absent from baseline): none found
- Newly passing (red in baseline, green here): 5
  - Exists eliminates into Prop only: its witness stays inside proofs
  - a position proved in range from the loop's bounds leaves no check
  - a universe never holds itself
  - levels do not include each other
  - lib/markup.laws.wax verifies
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-b1d8bf454814d3e1, 8.0M)
- Setup: 56 s (toolchain script); run: about 105 min
- Notes: job-slot.sh waited 600 s twice; four guarded tests were killed by the caps (run.sh line 310 "Killed" lines).
