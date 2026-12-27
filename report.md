# Landing suite: land-cloud-proposition-laws

## Setup warnings
none

- Branch: land-cloud-proposition-laws f8bd3ed "test: proofs of propositions, the whole suite"; first parent 1629d2f; main 6e8ed78
- Areas asked: (none) — whole suite. Areas run: whole suite.
- Baseline: 28cd9d7 (5 minutes old) "chore: wax full suite 6249 ✓, 311 ✗ in 497 tests, 7329 s ..."
- This run: wax tests: 6291 ✓, 307 ✗, 23 ⊘ skipped in 498 tests, 9456 s
- Baseline:  wax tests: 6249 ✓, 311 ✗, 23 ⊘ skipped in 497 tests, 7329 s
- NEWLY FAILING: none. NEW (file not in baseline): none counted.
- NEWLY PASSING: 4
  - a parameter that stays meets a result that is a function
  - a proposition implies itself by the function giving its proof
  - the axioms a law rests on
  - wax --sandbox refuses a process
- Run's own note: regression red and not in test/reds.txt: wax/test_guardrails.wax: boxed-any (also red in baseline)
- Samples folder present; native wax built: hello green with the tree's compiler; compiler packed: yes (wax1-838d0937e036a25b, 5.7M)
- Setup: 34 s; run: ~158 min (test_certificates.sh, test_language_proof.sh ran very long)
