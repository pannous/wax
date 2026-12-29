# Cloud landing suite: land-cloud-fourteenth-proofs

## Setup warnings
none

- Branch: land-cloud-fourteenth-proofs 879616b3 "test: both Lean proofs on the frozen kernel batch"; first parent 580d5a9a; main 7538b473
- (The triggering branch land-cloud-cascade-one-search was already claimed by another run, so this run took the next unclaimed one.)
- Areas: from the commit's cloud-areas line: language_proof checker_proof. Areas asked: checker_proof, language_proof. Areas run: both.
- Baseline: d6b0483b (22 min old) full suite 6591 ✓, 281 ✗ in 502 tests; neither test_checker_proof.sh nor test_language_proof.sh is red there.
- This run: wax tests: 32 ✓, 1 ✗, 0 ⊘ skipped in 2 tests, 2601 s

## NEWLY FAILING
- ✗ test_checker_proof.sh ran to its end: got stopped
  Cause: guarded.sh killed a runaway: the tree took 9.0 GB, past the 9 GB cap (largest: lean -R . -o program_part_5.olean program_part_5.lean, 7.3 GB). It may be this sandbox's memory cap rather than a regression; I did not check.
## NEW: none. NEWLY PASSING: none (language_proof green).
- Native wax built: yes (hello 13 ✓). Compiler packed: yes (wax1-773886507ce221c9, 7.9M). Setup+hello ~6 min; run 43 min.
