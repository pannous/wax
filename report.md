# Cloud landing suite: land-cloud-extending-class-of-module

## Setup warnings
none

- Branch: land-cloud-extending-class-of-module, 0a56ca7, "fix: a message names one of two classes of one name by its place, `Set (line 1 of bag.wax)`, never by the compiler's key"
- First parent: 40a8f09; origin/main: 00c6397
- Areas asked: none (no cloud-areas line); whole suite run. Areas run: whole suite (501 tests). Samples folder present.
- Baseline: bad3e8e (76 min old) `6438 ✓, 288 ✗, 23 ⊘ in 501 tests, 11197 s`
- This run: `wax tests: 6439 ✓, 290 ✗, 23 ⊘ skipped in 501 tests, 1`... 6439 ✓, 290 ✗, 23 ⊘ skipped in 501 tests, 10011 s
- NEWLY FAILING (2, both in test/test_keyword_wanted.wax, which the failing-lines point to, a class named Square):
  - ✗ class Square implements Shaped { side: int; area() := side * side }: got line 42:7: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: class Square implements Shaped { side: int; area() := side * side }, expected it compiles
  - ✗ Square(3).area(): got line 43:27: Square takes a value for each of its fields: : check("Square(3).area()", Square(3).area(), 9), expected it compiles
  (Likely related: Bracket.Square is an enum value named Square in the types; a class of that name now reads as a value.)
- NEW lines (file not in baseline): none found
- NOT RUN: none
- NEWLY PASSING: 0
- Native wax built: yes (tree's own wax1-a55e05edbfe1f24e)
- Compiler packed: yes (9.3M)
- Setup: 34 s; run: ~167 min
