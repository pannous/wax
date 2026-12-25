# Cloud landing suite: land-cloud-forced-class

## Setup warnings
none

- Branch: land-cloud-forced-class fa569a7 "feature(minor): a map forced into a class drops the fields it does not know"
- First parent: a6dc43a; main: 3d0c446
- Areas asked: (none) — whole suite. Areas run: whole suite (485 tests)
- Baseline: e0ba00c, 54 minutes old (main's test/results.txt)
- Summary: wax tests: 5870 ✓, 366 ✗, 21 ⊘ skipped in 485 tests, 9533 s
- Baseline summary: wax tests: 5858 ✓, 368 ✗, 21 ⊘ skipped in 485 tests, 5925 s
- Samples folder present; nothing under NOT RUN.

## NEWLY FAILING (2, both in test_records.wax)
✗ a class's own text shows its instances, in a list too: got ["tint 1", "[Tint{argb: 1}, Tint{argb: 2}]"], expected ["tint 1", "[tint 1, tint 2]"]
✗ a new overload of a library word for the program's own type is a method: got "Point{x: 3, y: 4}", expected "a point"

## NEW lines (test file not in baseline): 0

## NEWLY PASSING: 4
✗→✓ as! forces a value by the wanted type's lossy rule: an int wraps into a byte
✗→✓ as! wraps 2^63 into an i64
✗→✓ as! wraps an int into an i32: 2^31
✗→✓ as! wraps an int into an i32: 2^40

- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-df27982f81052f2f, 4.8M)
- Setup: 34 s; run: ~159 minutes (9533 s)
