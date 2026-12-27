# Cloud landing suite: land-cloud-library-shaped-once-3

## Setup warnings
none

- Branch: land-cloud-library-shaped-once-3 @ 6e5ecdb — "fix: a kept module holds every line whose reading declares something"
- First parent: de82fed; origin/main: 0270182
- Areas: whole suite (no cloud-areas line). Areas asked: (none); areas run: all.
- Baseline: b9e0fb6 (29 minutes old): 6102 ✓, 327 ✗, 20 ⊘ in 488 tests, 7651 s
- This run: 6123 ✓, 324 ✗, 20 ⊘ skipped in 490 tests, 6976 s
- NEWLY FAILING: none
- NEW lines (test files not in baseline): none by name comparison
- NEWLY PASSING: 3
✗ channel "chat" is the machine-wide channel of that name, listening from its assignment on
✗ chat = channel "chat"
✗ chat.send("hi")
- Native wax built: yes (hello green, 13 ✓ in 8 s)
- Compiler packed: no — scripts/compiler-build.sh pack failed ("tar: wax-seed: file changed as we read it; /tmp/build.tar.xz was not written"); a stale file may sit at that path and is not pushed as valid
- Setup: 30 s; run: ~116 minutes
- The 324 red lines are the old "_wanted" reds also red in the baseline.
