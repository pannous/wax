# Landing suite: land-cloud-started-proven

## Setup warnings
none

Branch: land-cloud-started-proven, 5bf0d5c "feature(minor): the checker's theorems hold from a program's own start, one statement after the other, quotients included"
First parent: 0a87812; main: f386dc2
Areas: cloud-areas line present.
Areas asked: checker_proof language_proof
Areas run: checker_proof language_proof (test_checker_proof.sh, test_language_proof.sh both have result files)
Baseline: ae7c959 (23 min old) full suite: 6282 ✓, 309 ✗ in 498 tests (holds no line for either test file)
This run: wax tests: 31 ✓, 1 ✗, 0 ⊘ skipped in 2 tests, 3209 s

NEWLY FAILING: none by name against baseline's lines for these files, but the baseline holds no result for them, so the red is NEW:
- NEW (wax/test_checker_proof.sh, 1): ✗ test_checker_proof.sh ran to its end: got stopped
  The run printed: "regressions, red and not in test/reds.txt: wax/test_checker_proof.sh"
  Earlier in the run guarded.sh killed a runaway: lean -R . -o found.olean found.lean took 9.0 GB, past the 9 GB cap (likely the cause of "got stopped").
Newly passing: 0
Native wax built: yes (hello green, 13 ✓, 9 s)
Compiler packed: yes (wax1-6210d603c5bb0735, 6.8M)
Setup: ~35 s; run: ~53.5 min
