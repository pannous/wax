# Cloud landing suite: land-cloud-passed-over-4

## Setup warnings
none

- Branch: land-cloud-passed-over-4, 4e59520, "feature(minor): a call that passes over a nearer function for the library's says so, naming both"
- First parent: 57b8a5e; main: c318393
- Areas asked: none (no cloud-areas line), whole suite. Areas run: whole suite (490 tests).
- Baseline: bc48b51 (18 minutes old): wax tests: 6114 ✓, 333 ✗, 20 ⊘ skipped in 490 tests, 6929 s
- This run: wax tests: 6123 ✓, 326 ✗, 20 ⊘ skipped in 490 tests, 8204 s
- Native wax built / hello: hello green (13 ✓). Compiler packed: yes (wax1-75fc661cabe27c39, 5.1M)
- Setup: 48 s. Run: about 137 min.
- Samples folder: present.

## Newly failing (by name vs baseline: 2)
✗ a law computes through functions calling each other, reached through a third
✗ a list of a subtype's values computes

The runner also lists as regressions (red, not in test/reds.txt):
- wax/test_guardrails.wax: boxed-any
- wax/test_theory_elaborate.wax: a law computes through functions calling each other, reached through a third
- wax/test_theory_subtypes.wax: a list of a subtype's values computes
(boxed-any is already red in the baseline under the same name if the count above is non-zero.)

## NEW lines (test file absent from baseline): none checked beyond the above

## Newly passing: 9
✗ a bound no hypothesis gives is not Proved
✗ a standalone wax runs a program and verifies a file with no seed folder beside it
✗ refl proves what computes to the same
✗ wax verify gives each axiom and law its verdict, from any folder
✗ wax verify: a broken law shows its counterexample
✗ wax verify: a law nobody proved is Tested
✗ wax verify: a law over nat is proved by induction
✗ wax verify: a law with its proof is Proved
✗ wax verify: an unproven law shows as Unproven
