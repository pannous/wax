# Cloud landing suite: land-cloud-fourteenth

## Setup warnings
none

- Branch: land-cloud-fourteenth, d6e730d: test: the frozen kernel batch, what its last branches touch
- First parent: 580d5a9; main: 7538b47
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: alias_page check conversion conversion_page direct_run_proof_steps dynamic effects exact functions functions_calls hello indexing_note indexing_page json law_runs laws_page lists number_page numbers operators optional_page router rules samples string_page subtype subtype_page texts theory theory_arithmetic theory_effects theory_overloads theory_statements theory_subtypes theory_values types 
- Areas run: all 36 asked (82 test files); none INCOMPLETE; nothing under NOT RUN; samples ran (samples/ present), test_samples.sh green
- Baseline: d6b0483, 41 minutes old at fetch: "chore: wax full suite 6591 ✓, 281 ✗ in 502 tests"
- This run: wax tests: 2362 ✓, 140 ✗, 3 ⊘ skipped in 82 tests, 3863 s
- Baseline summary: wax tests: 6591 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 11232 s (whole suite)

## Newly failing (1, by test name vs. the baseline's full results)
- ✗ a bound no hypothesis gives is not Proved (wax/test_theory_arithmetic.wax; the run's own summary lists it as "red and not in test/reds.txt")

## NEW lines (test files absent from the baseline)
none found (the baseline has no per-file markers, so this is judged by name)

## Newly passing (8, against test/reds.txt of main, for the files that ran)
a dividend is its Euclidean quotient times the divisor plus its remainder; a proposition implies itself by the function giving its proof; a theorem is proved by the law its `by` names; a theorem is proved by the laws `by` names in parentheses; a theorem is proved by the laws its `by` names, one after the other; the Euclidean remainder is never negative; the axioms a law rests on; the type of i names the argument before it

The other 139 reds of this run are already red in the baseline. Many are theory, effects and *_wanted tests.

- Native wax built: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes (wax1-773886507ce221c9, 7.9M)
- Setup: 36 s; run: 64 minutes
