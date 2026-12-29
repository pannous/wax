INCOMPLETE: theory_* (run.sh refuses the literal pattern "no test of theory_*"; it was dropped, though the theory area ran and matched theory_* test files)

# Cloud results: land-cloud-law-library-value-2

## Setup warnings
none

- Branch: land-cloud-law-library-value-2 e25807d "test: the proof areas with trials over any"; first parent 2a43356; main bad3e8e
- Areas asked: certificates checker_proof direct_run_proof_steps functions_calls json law_runs laws_page laws_wanted modules modules_wanted proof_page proof_refusals_wanted proof_wanted proposition_page proposition_wanted rules samples shared_library subtype_laws theory theory_* verified_build yaml  (from cloud-areas line)
- Areas run: all asked except literal theory_*; 52 test files
- Baseline: ee3091e (3 minutes old, whole suite): wax tests: 6444 ✓, 289 ✗, 23 ⊘ in 501 tests
- This run: wax tests: 1102 ✓, 135 ✗, 3 ⊘ skipped in 52 tests, 5240 s; failed: test_proof_wanted.wax test_proposition_page.wax
- NEWLY FAILING: none (by test name; all 135 red lines are also red in baseline)
- NEW lines: 0
- NEWLY PASSING: 3 (a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other)
- Native wax built: yes (hello 13 ✓). Compiler packed: yes (wax1-9a85c4919bf89b61, 7.2M)
- Setup: 37 s toolchain; run 5240 s (~87 min). Samples folder present, samples ran.
- NOT RUN: none
- Note: many red lines are in theory/*_wanted tests (red in baseline too); the job-slot warned of long lean/check holds.
