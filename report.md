# Cloud landing suite: land-cloud-fortysixth-proofs

## Setup warnings
none

- Branch: land-cloud-fortysixth-proofs 6eb01e6c — "test: the whole queue with the fast shifts and the number arms, both language proofs"
- First parent: 0e2d41eb; origin/main: 5e42b956
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: certificates checker_proof hello json language_proof law_runs laws lean_export library maps_page native records reflection shift_count theory_elaborate theory_induction theory_verify
- Areas run: all of them (every asked area has a result file)
- Baseline: 9917167b, 51 minutes old, full suite (6761 ✓, 274 ✗)
- This run: `wax tests: 1132 ✓, 57 ✗, 3 ⊘ skipped in 28 tests, 8318 s`
- NEWLY FAILING: none (all 57 red names are red in the baseline too, including lib/markup.laws.wax verifies, which the runner flags "not in test/reds.txt")
- NEW lines: none
- NEWLY PASSING: not meaningful for an areas run (the by-name comparison also lists the baseline's reds of unrun files); no asked test file went from red to green.
- Reds by file: theory_elaborate 34, theory_verify 10, theory_elaborate_wanted 4, theory_verify_wanted 4, theory_induction 3, library 1 (markup.laws verifies: 4 type changed), reflection_wanted
- Native wax built: yes (tree's own). Compiler packed: yes (wax1-38d54570b97c25a0, 8.0M)
- Setup: 56 s. Run: about 139 minutes.
