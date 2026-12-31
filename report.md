# Cloud landing suite: land-cloud-unjudged-proof

## Setup warnings
none

- Branch: land-cloud-unjudged-proof, ba209dc5 "chore: areas for the cloud"; first parent 487b69ce; main at dd002240 when claimed (eb9e9ac0 at the baseline fetch)
- Areas: from the commit's `cloud-areas:` line (60 areas). Areas asked: 60; areas run: all 60 (no NOT RUN, no INCOMPLETE). Samples folder present.
- Baseline: main's test/results.txt, commit 1ed4849b, 74 minutes old (full suite, 6855 ✓, 275 ✗ in 508 tests)
- This run: wax tests: 1529 ✓, 130 ✗, 3 ⊘ skipped in 65 tests, 12883 s
- The run's own regression list (red and not in test/reds.txt): test_direct_run_proof_steps.wax (2: "a proposition with a witness stands beside a page's markup", "an enum's parameter p is its own, not the p of a library"), test_theory_verify.wax (1)
- NEWLY FAILING vs baseline (1, by name): ✗ a proof is taken in a function's body where a condition or the provers make the values equal (wax/test_theory_verify.wax)
- NEW lines (test file absent from baseline): not separately counted
- NEWLY PASSING (restricted to tests that ran): 3: a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other
- Native wax built: yes (hello green, 13 ✓ in 9 s); compiler packed: yes (wax1-4bf453a7f28e8255, 8.0M)
- Setup: 33 s; run: ~215 minutes
- One test process was Killed by guarded.sh (run.sh line 310), which was a cap kill (its test is red); run finished normally.
