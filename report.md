# Cloud landing suite: land-cloud-two-laws (3 laws newly red)

## Setup warnings
none

- Branch: land-cloud-two-laws 3dfc2af "test: the laws of collections and hash in the cloud"; first parent e135642; origin/main e135642
- Areas: cloud-areas line present: certificates law_runs laws_page collections hash. Areas asked = areas run (all 5 have results). NOT RUN: none.
- Trigger note: the push event named land-cloud-four-laws, which already had cloud-results; this run took the only unclaimed branch.
- Baseline: e135642, 2 hours ago (full suite, 6709 ✓, 273 ✗ in 504 tests). Only the test files that ran are compared.
- This run: wax tests: 114 ✓, 3 ✗, 0 ⊘ skipped in 5 tests, 2163 s; failed: wax/test_certificates.sh
- Newly failing (all in wax/test_certificates.sh; these passed in the baseline):
  - ✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 100 unasked, 649 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
  - ✗ a law by a law of an earlier run turns no certificate down in the next: got certificates: 670 hit, 26 unasked, 4 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
  - ✗ a proof by a module's axioms turns no certificate down in the next run: got 2
  (The "kernel changed" counts suggest the cloud-built kernel differs from the one the certificates were made with.)
- NEW lines: 0. Newly passing: 0.
- Native wax built: not separately checked; hello was green on the tree's compiler. Compiler packed: yes (wax1-9b80d0f7449dd973, 7.7M).
- Setup 27 s; run 36 min (2163 s), which includes long waits on job slots held by verify.wasm.
