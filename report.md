# Cloud landing suite: land-cloud-tool-read-20

## Setup warnings
none

- Branch: land-cloud-tool-read-20, 77f5bccf "test: the cloud's run of tool-read-20"; first parent 6b81bcaa; origin/main 99f347cc
- Areas: from the commit's `cloud-areas:` line: language_proof laws_proof (not the whole suite)
- Areas asked: language_proof laws_proof
- Areas run: language_proof laws_proof (both result files present)
- Baseline: main's test/results.txt, commit 1ed4849b, 3 hours old ("chore: wax full suite ... at 84d9460")
  - baseline: wax tests: 6855 ✓, 275 ✗, 23 ⊘ skipped in 508 tests, 10998 s (whole suite)
  - this run: wax tests: 36 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 1819 s; failed: wax/test_language_proof.sh wax/test_laws_proof.sh
- Newly failing: none by name against the baseline (the baseline holds no line for either file).
- NEW (the baseline holds neither test file), 2 red lines, one per file:
  - wax/test_language_proof.sh (1 ✗, 33 ✓): ✗ no function but makers of texts and messages comes to an operation without a meaning, of whose runs a theorem would say nothing: got cases: show (Expression) -> text
  - wax/test_laws_proof.sh (1 ✗, 3 ✓): ✗ no function but makers of texts and messages comes to an operation without a meaning, of whose runs a theorem would say nothing: got laws: show (Expression) -> text
  - The run reported both as "regressions, red and not in test/reds.txt".
- Newly passing: 0
- Native wax built: hello passed (13 ✓) with the tree's compiler; no native build errors noted
- Compiler packed: yes, wax1-effc936cdbeb41e6 (8.5M)
- Setup: 42 s; run: about 30 minutes (1819 s)
