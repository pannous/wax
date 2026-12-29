# Cloud landing suite: land-cloud-block-denotes

## Setup warnings
none

- Branch: land-cloud-block-denotes, 30a50691, "test: block-denotes in the cloud"; first parent 6bed040c; main 7538b473
- (land-cloud-sorted-set-a, newer, was already claimed at the same commit by another run, so I took the next branch.)
- Areas: cloud-areas line present (38 areas): certificates direct_run_proof_steps dynamic equality_page equality_wanted erasure functions functions_calls functions_returns functions_wanted generic_fields guardrails law_runs laws_page lsp matching native proof_wanted quotient_wanted reflection_page reflection_wanted rules samples self subtype_page theory theory_arithmetic theory_logic theory_statements theory_values theory_verify type_page type_wanted typed_rules types types_letter types_own units 
- Areas asked: same list. Areas run: 70 test files ran (71 result files); test_native.sh was skipped by the runner (nothing under its paths changed). No area missing found by hand check.
- Baseline: 4fad6394, 63 minutes old at the time (full suite: 6597 ✓, 281 ✗, 23 ⊘ in 502 tests)
- This run: wax tests: 1629 ✓, 156 ✗, 4 ⊘ skipped in 70 tests, 7128 s
- NEWLY FAILING (2, both one test, test_certificates.sh):
  ✗ test_certificates.sh exited 137
  ✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: /home/user/wax/data/wax-tests/wax1-1ee8a6b6742b0d15/bin/wax /home/user/wax/data/wax-tests/wax1-1ee8a6b6742b0d15/bin/wax-seed/verify.wasm --s
  The certificates test hit guarded.sh's 3600 s cap (verify.wasm ran, ~4 GB RSS, over an hour): a timeout/runaway, red in the new run.
- NEW lines (test file not in baseline): not separately computed (baseline has no per-file attribution); none surfaced beyond the above.
- NEWLY PASSING (3): a position proved in range from the loop's bounds leaves no check;a universe never holds itself;levels do not include each other; (also "fixed, green now": test_theory "the axioms a law rests on", test_theory_verify "a proposition implies itself...")
- Native wax built: yes (hello green, 13 ✓ in 13 s). Compiler packed: yes (7.8M, wax1-1ee8a6b6742b0d15).
- Setup: ~46 s. Run: ~119 min (7128 s). Samples folder present.
