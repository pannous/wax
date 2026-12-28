# Cloud landing suite: land-cloud-any-method-library-word

## Setup warnings
none

- Branch: land-cloud-any-method-library-word, 060a3fe, "chore: cloud areas". First parent not available (shallow clone, deepen failed). origin/main 581bf9b.
- Areas: from the commit's `cloud-areas:` line (untyped_member types property_page dynamic python_wanted subtype_page subtype_lists_wanted subtype_wanted lists overloading operators functions_calls rules samples packages native direct_run_proof_steps). test_native.sh was skipped by run.sh itself (nothing under native/emit/format changed vs origin/main). Areas asked vs run: 27 tests ran; no per-area NOT RUN check beyond that.
- Baseline: d15daec, 2 hours ago (full suite: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests).
- This run: 843 ✓, 11 ✗, 3 ⊘ skipped in 27 tests, 2045 s. Failed files: test_subtype_lists_wanted, wax/test_operators_wanted, wax/test_overloading_wanted, wax/test_subtype_wanted.
- NEWLY FAILING (by test name vs baseline): none. All 11 red lines are already red in the baseline (all *_wanted tests).
- NEW lines: none.
- Newly passing: 1 reported by the run itself: test_subtype_wanted.wax: "the type of i names the argument before it" (the baseline-name diff cannot be restricted to the files that ran, so no further count).
- Native wax built: hello green with the tree's compiler (no build error seen). Compiler packed: yes (wax1-01d4173ec497d239, 7.2M).
- Setup 35 s; run ~34 min.
