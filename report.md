# Cloud landing suite: land-cloud-unjudged-proof-2

## Setup warnings
none

Branch: land-cloud-unjudged-proof-2 6dd3dec7 "chore: areas for the cloud"; first parent 31e6628f; main eb9e9ac0
Areas asked: certificates check direct_run_proof_steps hello proof_page proof_wanted records samples theory theory_effects theory_elaborate theory_induction theory_proof_steps theory_statements theory_subtypes theory_values theory_verify theory_verify_wanted verified_build 
Areas run: areas run (cloud-areas line in the commit), all 19 asked areas have result files; NOT RUN: none
Baseline: 1ed4849b (3 hours old) full suite: wax tests: 6855 ✓, 275 ✗, 23 ⊘ skipped in 508 tests, 10998 s; fa
This run: wax tests: 845 ✓, 124 ✗, 3 ⊘ skipped in 40 tests, 4442 s; failed

NEWLY FAILING (1):
✗ a proof is taken in a function's body where a condition or the provers make the values equal: got 2, expected 0  (wax/test_theory_verify.wax; run.sh flags it as red and not in test/reds.txt)

NEW lines (file absent from baseline): 0
Newly passing: 150 (counted against the whole baseline, not restricted to the areas run; 'fixed, green now' per run.sh: wax/test_theory_logic.wax: Exists eliminates into Prop only: its witness stays inside proofs)
Other reds (124 total in run) are all also red in baseline apart from the one above; files red: theory*, test_proof_wanted.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-e6c80ca919d014c0, 8.0M).
Setup: 35 s toolchain; run: ~74 min (4442 s).
