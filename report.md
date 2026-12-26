# Cloud landing suite: land-cloud-index-position-3

## Setup warnings
none

- Branch: land-cloud-index-position-3 d622cd7 — refactor: the words giving an index or a position give it by their written result, no conversion called
- First parent: ce52f56; origin/main at fetch: 08681e7
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all.
- Baseline: d1b67fb 2 hours ago — wax tests: 6000 ✓, 357 ✗, 20 ⊘ skipped in 486 tests, 6260 s; failed: test_R_wanted.w
- This run: wax tests: 6020 ✓, 361 ✗, 20 ⊘ skipped in 487 tests, 7411 s; failed: test_R_wanted.w
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (build.tar.xz 8.9M). Setup 36 s; run ~124 min.
- Samples folder present.

## NEWLY FAILING (10)
✗ Lean takes every module, no theorem left open
✗ a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels
✗ print passes a text's bytes and a line's end on to the host, all of them or the first ones and the program ends, whatever the host answers
✗ the emitted wasm of these functions, the library's own among them, is what their forms compile to
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with
✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean
✗ the kernel's rules of universe levels are right: simplifying, a function type's level, comparing and equating levels
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean

Lean/proof-related ones may be timeouts (guarded.sh killed 2 tests; a sibling lean 'Type mismatch' at levels.lean:1415 is real output).

## NEW lines: 0

## NEWLY PASSING (6)
✗ < with a condition makes a new type of the values that meet it
✗ a declared index holds the value counted its way
✗ a position meeting brackets is converted to an index
✗ a standalone wax runs a program and verifies a file with no seed folder beside it
✗ arithmetic keeps a position a position
✗ type Port < int where 0 <= it and it < 65536
