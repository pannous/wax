# Landing suite: land-cloud-ill-typed-axiom-proofs

## Setup warnings
none

- Branch: land-cloud-ill-typed-axiom-proofs, 6e4bedd, "test: the areas of ill-typed-axiom that did not run"
- First parent: edde6d5 (the clone is shallow, so I took it from `git cat-file`); main: 021e2af
- Areas: from a `cloud-areas:` line, 15 areas (38 test files ran, counting dependencies).
- Areas asked: theory theory_verify theory_statements theory_logic theory_connectives theory_elaborate check checker_proof enum_page enum_letters_wanted proof_page proof_refusals_wanted law_runs laws_page direct_run_proof_steps
- Areas run: all of them. No NOT RUN files.
- Baseline: 021e2af, 2 minutes old, "chore: wax full suite 6295 ✓, 309 ✗, 23 skipped in 499 tests ...". It holds the whole suite, so its red lines are not limited to these areas.
- This run: wax tests: 765 ✓, 118 ✗, 0 ⊘ skipped in 38 tests, 5169 s
- NEWLY FAILING: 0
- NEW lines: 0
- NEWLY PASSING: 4 (matched by name against the baseline's reds):
  - a position proved in range from the loop's bounds leaves no check
  - a universe never holds itself
  - an axiom is reported
  - levels do not include each other
- The run printed that wax/test_proof_refusals_wanted.wax "an axiom is reported" is fixed and green; test/reds.txt would record it.
- 118 red lines remain in this run. Every one is also red in the baseline, in the theory_* files; they are old reds.
- Native wax built: yes (hello green, 13 ✓).
- Compiler packed: yes (wax1-8f81f244925aa916, 5.7M).
- Setup: 44 s. Run: about 86 min (hello 12 s).
