# Cloud landing suite: land-cloud-forced-conversion

## Setup warnings
none

- Branch: land-cloud-forced-conversion a6dc43a "feature(minor): x as! T forces a value by the lossy rule its type declares"
- First parent: 37a056c; origin/main: 3d0c446
- Areas asked: (none) / Areas run: whole suite (485 tests, samples ran)
- Baseline: bb05c3b, 63 minutes old at run time (full suite)
- Baseline: wax tests: 5851 ✓, 368 ✗, 21 ⊘ in 485 tests, 5267 s
- This run:  wax tests: 5867 ✓, 366 ✗, 21 ⊘ in 485 tests, 7043 s
- Native wax built: yes (hello green); compiler packed: yes (wax1-dcbb41932cff87b6, 4.8M)
- Setup 29 s; run about 117 min

## NEWLY FAILING (2)
✗ a class's own text shows its instances, in a list too: got ["tint 1", "[Tint{argb: 1}, Tint{argb: 2}]"], expected ["tint 1", "[tint 1, tint 2]"]
✗ a new overload of a library word for the program's own type is a method: got "Point{x: 3, y: 4}", expected "a point"

## NEW lines (test file absent in baseline)
none counted (comparison by test name)

## NEWLY PASSING: 4
✗ as! forces a value by the wanted type's lossy rule: an int wraps into a byte
✗ as! wraps 2^63 into an i64
✗ as! wraps an int into an i32: 2^31
✗ as! wraps an int into an i32: 2^40

NOT RUN: none
