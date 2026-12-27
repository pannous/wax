# Cloud landing suite: land-cloud-error-raised-at-call

## Setup warnings
none

- Branch: land-cloud-error-raised-at-call, 792cf71, "fix: an Error given to a call that takes none is raised with its own message"
- First parent: f386dc2; origin/main: f386dc2
- Areas asked: hello guardrails errors errors_wanted raise try_wanted optional_page optional_wanted overloading overloading_wanted any_call_result join_any theory_overloads samples direct_run_proof_steps (from a cloud-areas line). Areas run: the same 15.
- Baseline: 28cd9d7 (4 hours old): wax tests: 6249 ✓, 311 ✗, 23 ⊘ in 497 tests
- This run: wax tests: 169 ✓, 16 ✗, 3 ⊘ skipped in 15 tests, 2326 s
- NEWLY FAILING (by test name vs baseline): none
- NEW lines (test file not in baseline): none
- NEWLY PASSING: 0
- Note: run.sh printed "regressions, red and not in test/reds.txt: wax/test_guardrails.wax: boxed-any". The baseline already has boxed-any red (also one-fit, same-shape), so it is not new relative to the baseline.
- Red lines (all in the baseline): try X except Y fallback; effects of Fail/try; optional-as-ø (2); guardrails (one-fit, long-file, same-shape, boxed-any, one-owner, in-tree, copied-growth); refusals of refl/True/none; overloaded operators (2).
- Samples ran (test_samples.sh has ✓ lines, no ✗).
- Native wax built: hello green with the tree's compiler (no build errors noted). Compiler packed: yes (wax1-68875cf8ff8b6b53, 5.7M).
- Setup: 40 s. Run: 38 min.
