# Cloud landing suite: land-cloud-block-write-is-state

## Setup warnings
none

- Branch: land-cloud-block-write-is-state, 2475663 "test: block write is state"; first parent: not available (shallow clone, deepen failed to give HEAD^1); origin/main 6a12497
- Areas: from the commit's `cloud-areas:` line. Areas asked: callbacks check direct_run_proof_steps effects functions functions_calls hello law_runs loops mutability mutable_page rules samples signals theory
- Areas run: all of those (test files for each have result files; none NOT RUN). Samples folder present; samples ran (some skipped for missing wgpu/SDL3).
- Baseline: e5305cb (3 hours ago) 6539 ✓, 287 ✗, 23 ⊘ in 502 tests
- This run: 1252 ✓, 137 ✗, 3 ⊘ in 51 tests, 3768 s
- NEWLY FAILING (by test name vs baseline): none
- NEW lines (test file absent from baseline): none found
- Newly passing: not meaningfully computable per file (baseline holds all 502 tests; 148 baseline reds are in files not run). Run reports 2 "fixed, green now": wax/test_theory.wax: the axioms a law rests on; wax/test_theory_verify.wax: a proposition implies itself by the function giving its proof
- Run notes: "regressions, red and not in test/reds.txt": wax/test_functions.wax: a function that gives nothing is no map's, at the user's line (red in the baseline too, so not newly failing)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (/tmp/build.tar.xz, 7.8M)
- Setup: 32 s; run: ~63 min
