# Cloud landing suite: land-cloud-while-unwritten-result

## Setup warnings
none

- Branch: land-cloud-while-unwritten-result, 8709b9b, "fix: trial of a loop in a function without a written result, and a proof step with its type"
- First parent: 581bf9b; origin/main: 581bf9b
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: effects theory_effects theory_effects_wanted theory_induction theory theory_verify theory_verify_wanted theory_statements theory_elaborate proof_refusals_wanted laws_page proof_page types dynamic functions_calls rules samples native direct_run_proof_steps
- Areas run: all except `native`, which run.sh skipped: nothing under wax/extensions/native, core/emit, core/format.wax changed since origin/main. INCOMPLETE: native (skipped by run.sh, not a failure)
- Baseline: d15daec, 2 hours ago, "chore: wax full suite 6429 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, census failed: letters.wax line 17 and functions.wax line 18 both define NO_RESULT(), at 32efa78"
- This run: wax tests: 1048 ✓, 136 ✗, 3 ⊘ skipped in 45 tests, 2694 s
- Baseline: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests (full suite, so only overlapping tests were compared)

## NEWLY FAILING (1)
- wax/test_theory_induction.wax: a step of a proof along a number may have its fact written: got "double_even: Proved\nuses: double(k) + 2 == double(n), for double_even\nuses: 0 == double(n), for double_even", expected "double_even: Proved"
  (run.sh also lists it as red and not in test/reds.txt)

## NEW lines (test files the baseline lacks): none identified

## NEWLY PASSING (2)
- a universe never holds itself
- levels do not include each other
(run.sh also reports as fixed, green now, and still in test/reds.txt: proof_refusals_wanted "an axiom is reported"; theory "the axioms a law rests on"; theory_verify "a proposition implies itself by the function giving its proof")

- Native wax built: yes (hello green, 13 ✓ in 8 s)
- Compiler packed: yes (wax1-86f994093d00a4fc, 7.2M)
- Setup: 56 s; hello run 8 s; run ≈ 45 min (2694 s)
