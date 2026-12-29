INCOMPLETE: certificates (no result file test_certificates*.txt)

# Landing suite: land-cloud-verify-names-user-line

## Setup warnings
none

- Branch: land-cloud-verify-names-user-line, 9cb7662, "test: verify lists the program's own checks"
- First parent: cdbc115; main: bad3e8e
- Areas: cloud-areas line (not whole suite)
- Areas asked: certificates theory_subtypes type_wanted proof_wanted subtype_page dynamic theory_verify laws_page
- Areas run: 12 test files (dynamic, dynamic_wanted, laws_page, proof_wanted, subtype_page, type_wanted, wax/theory_subtypes(+wanted), wax/theory_verify(+wanted), wax/type_wanted, ...)
- NOT RUN: certificates
- Baseline: bad3e8e, 3 hours old (hourly full-suite): 6438 ✓, 288 ✗, 23 ⊘ in 501 tests
- This run: 521 ✓, 53 ✗, 0 ⊘ in 12 tests, 2720 s (~45 min)
- NEWLY FAILING (1): ✗ wax check --strict refuses what is not proved: got "", expected "refused by unproved condition"  (test_type_wanted.wax / wax/test_type_wanted.wax; the runner also lists it as a regression not in test/reds.txt)
- NEW lines (test file not in baseline): none
- Newly passing: the baseline comparison was not restricted by file; the one clearly fixed is wax/test_theory_verify.wax "a proposition implies itself by the function giving its proof"
- Native wax built: hello green with the tree's compiler (8 s); compiler packed: yes (7.3M, wax1-4f04e23c94b79c14)
- Setup: 33 s
