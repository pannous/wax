# Cloud landing suite: land-cloud-three-premises

## Setup warnings
none

- Branch: land-cloud-three-premises, 3bbeaad "test: the checker's theorems over the kernel that types each text operation"; first parent 7fb6bce; main 6899916
- Areas: from the commit's cloud-areas line: checker_proof language_proof own_promise text_row hello
- Areas asked: checker_proof language_proof own_promise text_row hello; Areas run: the same five (all have result files)
- Baseline: 6899916 (2 hours ago) "chore: wax full suite": 6281 ✓, 310 ✗, 23 ⊘ in 500 tests
- This run: wax tests: 58 ✓, 1 ✗, 0 ⊘ skipped in 5 tests, 4285 s; failed: wax/test_checker_proof.sh
- NEWLY FAILING (in baseline): none
- NEW (file absent from baseline): 1, in wax/test_checker_proof.sh:
  ✗ test_checker_proof.sh ran to its end: got stopped
  (guarded.sh killed it: a lean process tree took 9.0 GB, past the 9 GB cap; the largest was 6.7 GB: lean -R . -o checker_constants.olean checker_constants.lean. 0 ✓ lines in that file.)
- NEWLY PASSING: 2, test_language_proof.sh "exited 137" and "ran to its end" (baseline: stopped after 60 min); all 31 ✓ now, took most of the 4285 s
- Native wax built: hello green (13 ✓), no build errors noted
- Compiler packed: yes (wax1-d512c2209a1730c4, 7.1M)
- Setup: 37 s; run: about 72 min
