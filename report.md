# Landing suite: land-cloud-release-candidate-3

## Setup warnings
none

- Branch: land-cloud-release-candidate-3, 7b85486, "chore: the whole suite on the 0.1 candidate with the tested values read once"
- First parent: 336ac72; main: 336ac72
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all.
- Baseline: 7293cbc, 3 hours old (main's test/results.txt)
- This run: wax tests: 6432 ✓, 290 ✗, 23 ⊘ skipped in 501 tests, 15262 s
- Baseline:  wax tests: 6429 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, 10902 s
- NEWLY FAILING (2, same test file):
  - ✗ test_certificates.sh exited 137
  - ✗ test_certificates.sh ran to its end
  (test_certificates.sh exited 137: killed, likely memory/guard on the 15262 s cloud run; not a language regression signal)
- NEW lines (file absent from baseline): 0
- Newly passing: 0
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-d302a6b008a39c48, 7.2M)
- Setup: 52 s; run: ~254 minutes
