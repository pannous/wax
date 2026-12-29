# Cloud landing suite: land-cloud-zeros-out-of-reach

## Setup warnings
none

- Branch: land-cloud-zeros-out-of-reach, fa7dac2 "chore: cloud run of zeros-out-of-reach on main"; first parent 374bb1e; main 449507e
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: array array_wanted direct_run_proof_steps effects functions functions_calls guardrails image list lists matrix native numbers rules samples subtype texts theory_elaborate theory_verify time_patterns traits type_page types 
- Areas run: all asked except native, which run.sh itself skipped ("nothing under wax/extensions/native ... changed since origin/main") → NOT RUN: test_native.sh
- Baseline: fd740ae, 2 hours old (main's test/results.txt, whole suite): wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 1
- This run: wax tests: 1614 ✓, 91 ✗, 3 ⊘ skipped in 43 tests, 2973
- Hello: green (13 ✓). Native wax: built/installed toolchain used, no build errors noted. Compiler packed: yes (wax1-8e2b7469aa05c78a, 7.8M)
- Setup 39 s; run 49 min

## NEWLY FAILING (1)
✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]
(baseline had it passing; run.sh lists it as "red and not in test/reds.txt" in wax/test_functions.wax)

## Other reds
run.sh also names as fixed-green: wax/test_subtype_wanted "the type of i names the argument before it", wax/test_theory_verify "a proposition implies itself by the function giving its proof". The other ~90 ✗ were already red in the baseline (by name).

## NEW lines (files absent from the baseline): none found
## NEWLY PASSING: 197 by raw name diff, but the baseline covers the whole suite, so this count is inflated by unrun files; not reliable.
