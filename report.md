# Cloud landing suite: land-cloud-same-object

## Setup warnings
none

- Branch: land-cloud-same-object, 6e970b6, "trial: the comparison of terms asks first whether they are one object"; first parent 72a73e1; main 7293cbc
- Areas: from the commit's `cloud-areas:` line (hello language_proof checker_proof), not the whole suite
- Areas asked: checker_proof hello language_proof. Areas run: hello, language_proof, checker_proof (all three have result files). NOT RUN: none.
- Baseline: 7293cbc, 2 hours ago (full suite 6429 ✓, 288 ✗ in 501 tests). Its results hold no test_checker_proof.sh, test_hello.sh or test_language_proof.sh lines.
- This run: `wax tests: 45 ✓, 2 ✗, 0 ⊘ skipped in 3 tests, 4050 s; failed: wax/test_checker_proof.sh`
- NEWLY FAILING (against baseline, by name): none among baseline-known tests.
- NEW red lines (test file absent from the baseline): 2, both in wax/test_checker_proof.sh:
  - ✗ test_checker_proof.sh exited 137
  - ✗ test_checker_proof.sh ran to its end: got stopped after 39 minutes, guarded.sh: killed a runaway: it took 9.0 GB, past the cap of 9 GB. The tree took it together, no process past the cap alone (8 processes; the largest, 7.1 GB: lean -R . -o program_read.olean program_read.lean)
  The cause looks like the cloud sandbox's 9 GB memory cap hit by the lean build, not a branch regression. This run cannot tell.
- hello: 13 ✓, 0 ✗ (9 s). language_proof: green.
- Newly passing: 0
- Native wax built: yes (hello green). Compiler packed: yes (wax1-705b4f7f1b8f2549, 7.6M)
- Setup: 323 s. Run: about 68 minutes (4050 s)
