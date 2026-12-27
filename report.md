# Cloud landing suite: land-cloud-list-of-class-2

## Setup warnings
none

Verdict: 2 NEWLY FAILING (both in test_dynamic.wax).

- Branch: land-cloud-list-of-class-2 @ d3e651a — fix: an empty list is mapped before a use settles its items' type, xs = []; xs.map(x => x * 2)
- First parent: could not resolve (git rev-parse HEAD^1 failed: 'Needed a single revision'; --deepen=1 did not fetch it). main: baacf12
- Areas asked: (none, no cloud-areas line). Areas run: whole suite.
- Baseline: 021e2af (2 hours old) chore: wax full suite
- This run: wax tests: 6302 ✓, 311 ✗, 23 ⊘ skipped in 499 tests, 12279 s; failed: test_R_wanted.wax test_agnostic_wanted.wax t, 12279 s (whole run ~3.4 h; test_certificates, test_language_proof, test_samples hit the guard caps)
- Baseline: wax tests: 6295 ✓, 309 ✗, 23 ⊘ skipped in 499 tests, 10704 s; failed: test_R_wanted.wax test_agnostic_wanted.wax t

## NEWLY FAILING (2)
✗ a list of anys as a list of floats takes the ints they hold as floats, and no text: got [[1, 2.5], [1, 7]], expected [[1, 2.5], []]
✗ an any holding a list is converted to a list of ints: got [[1, 2], [1, 2], [1, 7]], expected [[1, 2], [1, 2], [-1]]

NEW lines (test file absent from baseline): not computed separately; none seen beyond the above.
NEWLY PASSING: 0
NOT RUN: none (every test file has a ✓/✗ result); samples folder present (43 entries).
- Native wax built: not separately verified; hello green (13 ✓, 0 ✗) with the tree's compiler
- Compiler packed: yes (wax1-bd68e901ff8689c1, 5.7M)
- Setup: 409 s
- Note: first picked branch land-cloud-unsettled-result was already claimed by another run; my 'claim' push was a no-op. Claimed list-of-class-2 instead.
