# Cloud landing suite: land-cloud-text-index-walks

## Setup warnings
none

- Branch: land-cloud-text-index-walks, dab35bb, "perf: two long texts read in turn by place are each walked once, not from their start at every read"
- First parent: 6a12497; origin/main: 6a12497
- Areas: from the commit's `cloud-areas:` line (not the whole suite): hello texts text_words texts_words string_page text_row strsim compress lists maps_page interpolation effects effects_wanted json library native packages language_proof checker_proof theory_verify proof_page laws_page direct_run_proof_steps samples
- Areas asked = areas run, with one note: `native` was not run by the runner itself ("nothing under wax/extensions/native ... changed since origin/main"), so test_native.sh did not run. It is listed under NOT RUN, and the run's line is 31 tests.
- NOT RUN: test_native.sh (skipped as unchanged)
- Baseline: e5305cb, 4 hours old, full suite 6539 ✓, 287 ✗ in 502 tests
- This run: wax tests: 1072 ✓, 38 ✗, 3 ⊘ skipped in 31 tests, 8087 s
- NEWLY FAILING: none (all 38 red names appear in the baseline's reds)
- NEW lines (test file absent from baseline): none found
- NEWLY PASSING: not attributable. Baseline ✗ lines carry no file, and the baseline holds reds of tests that did not run here. The runner itself named one: wax/test_theory_verify.wax: "a proposition implies itself by the function giving its proof" is fixed, green now.
- Reds by file (all already red in baseline): test_effects_wanted 2, wax/test_effects 3, wax/test_effects_refusals_wanted 14, wax/test_theory_verify 15, wax/test_theory_verify_wanted 4
- A "Killed" line appeared in the run output (the guard ended one process); every result file that ran has a ✓/✗ line and "ran to its end".
- Samples folder present and test_samples.sh ran: green.
- Native wax: built with the tree (hello green). Compiler packed: yes (wax1-e7b66c263861ae53, 7.8M).
- Setup: ~400 s (toolchain 38 s plus hello). Run: 134 min.
