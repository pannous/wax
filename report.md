# Landing suite: land-cloud-twelfth-proofs

## Setup warnings
none

- Branch: land-cloud-twelfth-proofs @ 2aa8477d "test: both Lean proofs and the samples on the whole line"; first parent 3b0517fc; main 6b051aa5
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: check checker_proof direct_run_proof_steps dynamic language_proof samples
- Areas run: the same six (plus hello, run first)
- Baseline: 6b051aa5, 3 hours old (whole-suite 6568 ✓, 287 ✗ in 502 tests); not comparable by summary, areas only
- This run: `wax tests: 198 ✓, 0 ✗, 3 ⊘ skipped in 8 tests, 5628 s`
- NEWLY FAILING: none. NEW lines: 0. NEWLY PASSING: 0 (no red in the files that ran).
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-3241001a7e2cca3c, 7.9M)
- Setup: 55 s. Run: ~94 minutes (mostly the Lean proofs)
- NOT RUN: none
