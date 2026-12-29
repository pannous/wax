# Cloud landing suite: land-cloud-units-laws (all green)

## Setup warnings
none

- Branch: land-cloud-units-laws, 789a2a9, "test: units-laws in the cloud"
- First parent: e26a8d2 (shallow clone: deepen failed to resolve it, full hash from git log); main: 6a12497
- Areas: from commit's cloud-areas line. Areas asked: certificates law_runs laws_page samples units. Areas run: all five (test_certificates.sh, test_law_runs.wax, test_laws_page.wax, test_samples.sh, test_units.wax, test_units_wanted.wax). Samples folder present.
- Baseline: e5305cb, 3 hours old: 6539 ✓, 287 ✗ in 502 tests
- This run: wax tests: 129 ✓, 0 ✗, 3 ⊘ skipped in 6 tests, 2808 s
- NEWLY FAILING: none. NEW lines: none. Newly passing: n/a (no red in the areas run).
- Native wax built: hello green on the tree's compiler (no build error seen). Compiler packed: yes (wax1-61b4331ed6b52515, 7.8M).
- Setup 32 s; run 47 min (long job-slot waits on verify.wasm in certificates).
