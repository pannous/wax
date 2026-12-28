INCOMPLETE: modules* libraries* (no such test files exist in the tree; run.sh refuses wildcards, expanded to none)

# Cloud landing suite: land-cloud-build-says-why

## Setup warnings
none

- Branch: land-cloud-build-says-why, 10e0ee4, "test: the areas of a build that says why it is unchecked"
- First parent: 3b613af (fetched via deepen; rev-parse of origin/main failed in the shallow clone, main = 6899916 per fetch)
- Areas: from the commit's cloud-areas line. Areas asked: build_contracts build_identity cli cli_wanted hello libraries* modules* native theory_verify 
- Areas run: hello cli cli_wanted native build_contracts build_identity theory_verify (+ theory_verify_wanted), 9 tests
- Baseline: 6899916, 10 hours ago (full suite 6281 ✓, 310 ✗)
- This run: wax tests: 489 ✓, 21 ✗, 6 ⊘ skipped in 9 tests, 1112 s
- Failing files: wax/test_cli_wanted.wax, wax/test_theory_verify.wax, wax/test_theory_verify_wanted.wax
- NEWLY FAILING: none (all 21 red names are also red in the baseline)
- NEW lines: none
- NEWLY PASSING: none among the files run
- Native wax built: hello green with the installed toolchain; no build error seen
- Compiler packed: yes, wax1-1a815637e808e1ca, 5.8M
- Setup: 49 s; run: ~19 min
