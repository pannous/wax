# Cloud landing suite: land-cloud-term-under

## Setup warnings
none

- Branch: land-cloud-term-under, 7b04bfe "refactor: what gives a term under its bindings has a type name, a certificate's key follows from its question"
- First parent: 8e783c6; origin/main: 8e783c6
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: answers certificates direct_run_proof_steps hello laws_page loops proof_page subtype_laws theory verified_build
- Areas run: the same (hello, answers, certificates, direct_run_proof_steps, subtype_laws, theory* (21 files), verified_build, proof_page, laws_page, loops). NOT RUN: none. Samples folder present.
- Baseline: e135642, 6 minutes old (full suite, `wax tests: 6709 ✓, 273 ✗ in 504 tests`)
- This run: `wax tests: 716 ✓, 109 ✗, 0 ⊘ skipped in 36 tests, 3806 s`
- NEWLY FAILING: none (all 109 red tests by name are also red in the baseline)
- NEW lines (test file not in baseline): none
- NEWLY PASSING among the files that ran: 3
  - a position proved in range from the loop's bounds leaves no check
  - a universe never holds itself
  - levels do not include each other
- Native wax built: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes (wax1-744fb9fbe41a1639, 7.7M)
- Setup: about 2 min; run: about 63 min (3806 s)
