# Landing suite: land-cloud-axioms-ordered

FAILED: checker_proof timed out (the 3600 s cap, killed by guarded.sh); hello is green.

## Setup warnings
none

- Branch: land-cloud-axioms-ordered, 14ef206 "fix: the Lean modules that need much memory queue in the order they import each other"
- First parent: 692b14f; main: 6899916
- Areas: from the commit's `cloud-areas:` line. Areas asked: checker_proof hello. Areas run: checker_proof hello.
- Baseline: 6899916, 5 hours old (a full suite of 500 tests, 6281 ✓, 310 ✗). It holds no result file for checker_proof, so the red lines below are NEW.
- This run: `wax tests: 13 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 3613 s; failed: wax/test_checker_proof.sh`
- Newly failing: none against a baseline entry (the baseline has no checker_proof lines).
- NEW lines, all in wax/test_checker_proof.sh (2):
  - ✗ test_checker_proof.sh exited 137
  - ✗ test_checker_proof.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: lean -R . -o fresh_environment.olean fresh_environment.lean
- Newly passing: 0
- The tree's native wax built: yes. The compiler was packed: yes (wax1-9836b6683d14374b, 7.1 MB).
- Setup: 43 s. Run: about 60 minutes. The Lean modules were still compiling when the cap hit: given_ids and replacing were running, and fresh_environment was the last one. The box has 16 GB; one lean process used about 2 GB.
