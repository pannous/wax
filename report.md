# Landing suite: land-cloud-exact-roots-3

## Setup warnings
none

- Branch: land-cloud-exact-roots-3, cd127a6 "feature(minor): roots are exact without a use, √2 * √2 is 2 and ∛27 is 3, each a float where one is wanted"
- First parent: eb364f8; origin/main: eb364f8
- Areas: whole suite (no cloud-areas line). Areas asked: (none); Areas run: all 501 tests
- Baseline: eb364f8, 4 hours old; baseline summary: 6342 ✓, 302 ✗ in 500 tests
- This run: 6359 ✓, 305 ✗, 23 ⊘ skipped in 501 tests, 13257 s
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-146a73d2c77a52a6, 5.8M)
- Setup: 41 s; run: ~221 min (the first run was restarted once by me after a duplicate start)

## NEWLY FAILING (3)
✗ a type without the trait's operation is refused naming the trait
✗ test_certificates.sh exited 137
✗ test_certificates.sh ran to its end
Note: test_certificates.sh exited 137 (killed, likely the guarded 1800 s cap); its two lines are the likely cause; the trait line needs a look.

## NEW lines: 0
## NEWLY PASSING: 0
