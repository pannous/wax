# Cloud landing suite: land-cloud-map-words-whole

## Setup warnings
none

- Branch: land-cloud-map-words-whole, 272f3a3a "fix: a use never changes what a dot reads on a map, a module's word needs its brackets, m.items()"
- First parent: 3f03a706; origin/main: 3f03a706
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all 504 tests.
- Baseline: de771e88 (main test/results.txt), summary: 6762 ✓, 276 ✗, 22 ⊘ in 504 tests
- This run: 6731 ✓, 277 ✗, 22 ⊘ skipped in 504 tests, 15655 s (about 261 min)
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-926ea2cb31efb842, 7.9M)
- Setup: 55 s. Samples folder present.

## NEWLY FAILING (2)
- ✗ test_json.wax compiled and ran — test/test_json.wax line 15:1: no check takes (text, int, text); `{json: 5}.json` ("a map's .json is the function, not an entry")
- ✗ test_net.wax compiled and ran — "this map has no key "json"; write m[key] default 0 or m.get(key)"
Both look caused by this branch's map-dot change.

## NEW (test file absent from baseline): none
## NEWLY PASSING (1)
- ✗ test_playground.sh exited 137 (green now)

## NOT RUN: none
