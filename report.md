# Cloud landing suite: land-cloud-tool-read-14

## Setup warnings
none

- Branch: land-cloud-tool-read-14, ec3b947b, "test: the cloud's run of tool-read-14"
- First parent: 1e12ca60; main: 7c0b2b66
- Areas: from the commit (`cloud-areas: checker_proof`), not the whole suite. Areas asked: checker_proof. Areas run: checker_proof (wax/test_checker_proof.sh).
- Note: the first claim attempt landed on land-cloud-tool-read-16, which another run already held (the push was a no-op), so this run took read-14 instead.
- Baseline: main's test/results.txt at 1ed4849b, 36 minutes old: 6855 ✓, 275 ✗ in 508 tests.
- This run: `wax tests: 1 ✓, 1 ✗, 0 ⊘ skipped in 1 tests, 244 s; failed: wax/test_checker_proof.sh`
- Hello: green (13 ✓).

## NEW (the baseline holds no result file for test_checker_proof.sh): 1 failing line
- wax/test_checker_proof.sh: ✗ the forms of checker are exported: got wax/prove/forms_exported.wax line 217:43: this calls form_lean (line 149 of forms_exported.wax), which wax refuses ... line 195:38: this calls sorted_lean (line 213) ... line 232:1: this calls function_lean (line 232) ...
  (run.txt: "regressions, red and not in test/reds.txt")

## Newly failing (against the baseline's results for files it holds)
none comparable: the file is NEW to the baseline.

## Newly passing
0

- Native wax built: yes (hello green).
- Compiler packed: yes (wax1-d04da47031c28bd7, 8.5M).
- Setup: 30 s. Run: about 4 minutes.
