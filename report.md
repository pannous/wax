# Cloud landing suite: land-cloud-proofs-on-stack-3

## Setup warnings
none

- Branch: land-cloud-proofs-on-stack-3, 0e403c2 "test: the proofs proofs-on-stack-3"; first parent 766f6a4; origin/main 7293cbc.
- Areas: from the commit's `cloud-areas:` line: hello language_proof checker_proof. Areas asked = areas run (hello, language_proof, checker_proof).
- Baseline: 7293cbc, 70 minutes old (full suite 6429 ✓, 288 ✗ in 501 tests). It holds no result lines for test_language_proof.sh or test_checker_proof.sh, so every red line here is NEW (not comparable).
- This run: hello 13 ✓, 0 ✗. Areas run: `wax tests: 29 ✓, 5 ✗, 0 ⊘ skipped in 2 tests, 3535 s`.
- Newly failing against baseline (all in files the baseline lacks, so NEW):
  - test_checker_proof.sh exited 137 — guarded.sh killed it: tree took 9.2 GB, past the 9 GB cap (largest: `lean -R . -o program_read.olean program_read.lean`, 7.2 GB). Stopped after 33 min. Likely a memory-cap artifact of this sandbox, not necessarily a logic failure; the rest of checker_proof did not run.
  - test_language_proof.sh (3 lines, got empty): "print and what it does with the memory it shares with the host are compiled to what their forms mean"; "the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean"; "the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean". Their got text is empty (expected lists function signatures); 3 reds, 24 other ✓ lines in language_proof.
- NEW lines: test_checker_proof.sh 2, test_language_proof.sh 3.
- Newly passing: 0.
- Native wax built: yes (hello green). Compiler packed: yes (wax1-a4d534df43fc4d88, 7.7M).
- Setup: 34 s. Run: ~59 min (3535 s).
- NOT RUN: none, but checker_proof was cut short by the memory kill.
