# wax landing suite (cloud): land-cloud-loop-simple

## Setup warnings
none

- Branch: land-cloud-loop-simple, 92c9709 "wip: the simpler loop rule, counted by the whole suite"
- First parent: 562f320; main: b51367d
- Areas: whole suite (no cloud-areas line). Areas asked: (none); areas run: all.
- Baseline: 59eb03c, 3 hours ago (main's hourly full suite): 6737 ✓, 273 ✗, 23 ⊘ in 504 tests
- This run: 6763 ✓, 275 ✗, 23 ⊘ skipped in 504 tests, 10736 s
- Native wax built from the tree: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes (wax1-e9773f58b383a42c, 7.9M)
- Setup: ~315 s (toolchain + hello + pack); run: ~179 min wall (reported 10736 s)

## NEWLY FAILING (2)
- ✗ an optional is still known present in a loop whose calls do not empty it: got "check_loop_kept.wax line 5:64: no + takes (int?, int); the nearest: +(a: int, b: int) as int, line 50 of prelude.wax ..." (test/wax/test_check.wax)
- ✗ lib/markup.laws.wax verifies: got verifier exited 1: certificates: 1886 hit, 1000 unasked, 0 kernel changed, 0 axiom gone, 4 type changed, 0 value changed, 0 other question

## NEW lines (test file not in baseline): none
## NEWLY PASSING: 0

## NOT RUN (no ✓/✗ result)
test/test_earthquakes_wanted.wax, test/test_polymarket.wax, test/test_wikipedia.wax, test/test_world.wax, test/test_world_alone.wax, test/test_world_wanted.wax, test/wax/test_javascript.sh (network hosts blocked in the sandbox for the first six).
