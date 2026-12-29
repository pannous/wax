INCOMPLETE: laws (asked area has no test file in the tree: test/test_laws*.wax holds only laws_page and laws_wanted, which ran)

# Landing suite: land-cloud-fourth-shrinks

## Setup warnings
none

- Branch: land-cloud-fourth-shrinks 4479def "test: products of nats and the compiler shrinks behind the fourth batch"
- First parent: 235da76; origin/main: 449507e
- Areas asked (cloud-areas line, 67 areas): see commit. Areas run: all but `laws` (no such test file).
- Baseline: e5305cb, 31 minutes old at run time (full suite at 449507e): wax tests: 6539 ✓, 287 ✗, 23 ⊘ skipped in 502 tests, 1
- This run: wax tests: 2635 ✓, 138 ✗, 6 ⊘ skipped in 92 tests, 10546 s
- Compared by test name against main's full-suite baseline (areas run only):

## NEWLY FAILING (1)
✗ a law is proved with its remainder and its quotient in either order: got [0, 1], expected [1, 1]   (wax/test_theory_verify.wax; baseline had it green)

## NEW lines (file absent from baseline): 0
## NEWLY PASSING: 3
- a position proved in range from the loop's bounds leaves no check
- a universe never holds itself
- levels do not include each other

(The other 137 red lines are red in the baseline too.)

- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-ea9ec806c1f05f05, 7.8M)
- Setup: 34 s; run: 176 min (10546 s)
- Samples folder present; samples ran.
