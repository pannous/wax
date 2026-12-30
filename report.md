# Landing suite: land-cloud-mixed-records-whole

## Setup warnings
none

- Branch: land-cloud-mixed-records-whole, 6acc1d82, "fix: a map goes where a map of wider values is wanted, and becomes one with as, as a list does"
- First parent: unknown (the shallow clone could not resolve HEAD^1); main: 8e783c6b
- Areas asked: none (no cloud-areas line). Areas run: whole suite (504 tests)
- Baseline: e135642d, 3 hours old (full suite at main 2e4c941): 6709 ✓, 273 ✗
- This run: 6683 ✓, 275 ✗, 23 ⊘ skipped in 504 tests, 15619 s
- NEWLY FAILING (2):
  - ✗ samples/laws/kitchensink.wax compiles: got .../samples/laws/kitchensink.wax line 167:13: no map takes (list<int>, text); the nearest:, expected
  - ✗ test_class_page.wax compiled and ran (no got/expected text)
- NEW lines (file not in baseline): 0
- NEWLY PASSING: 0
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-2ef917d757355d04, 7.7M)
- Run: about 260 minutes; setup about 10 minutes. Long tests (test_certificates, test_checker_proof) were ended by their guards. test_samples.sh is red in both this run and the baseline.
