# Cloud landing suite: land-cloud-twelfth-hint

## Setup warnings
none

- Branch: land-cloud-twelfth-hint, 57b4803 "test: the hint of nested braceless calls on the whole line"; first parent 6466cde; main 6b051aa
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: call_page check functions functions_calls hello operators operators_wanted rules 
- Areas run: hello operators operators_wanted call_page functions functions_calls rules check (14 test files incl. functions_library/page/returns/wanted, check_wanted pulled in by the area names)
- Baseline: c3c3cc1, 2 hours old: "6568 ✓, 287 ✗ in 502 tests"
- This run: 497 ✓, 6 ✗, 0 skipped in 14 tests, 1042 s (hello alone: 13 ✓, 0 ✗)
- NEWLY FAILING (by test name vs baseline): none. All 6 red lines also red in the baseline:
  ✗ To square_english a number: return it times it: got line 22:4: nothing defines square_english, neither the program nor the library: To square_english a number: return it times it, expected it compiles
  ✗ a parameter of kind type takes a type, as one of Type does: got "lower_type.wax line 2:7: no f takes (Type); the nearest:\n  f(a: type) as (a) -> a, line 1 of lower_type.wax\ndefine f(a: Type) to take them: print f(int)(3)", expected "3"
  ✗ a type named after a universe is that universe: got "universe_alias.wax line 1:13: this gives Type(1), the type name says it gives Type: type kind = Type", expected "3"
  ✗ after to a definition head needs no parentheses: got line 18:72: no add_to takes (int, int); the nearest:, expected it compiles
  ✗ an English To definition, as to defines: got line 23:50: nothing defines square_english, neither as a function nor as a field of int: check("an English To definition, as to defines", square_english 3, 9), expected it compiles
  ✗ format brackets the reading taken inside a call's brackets once: got "square(x: int) as int := x * x\nprint(((square of 3) + \"a\"))", expected "square(x: int): int := x * x\nprint((square of 3) + \"a\")"
- NEW lines (file not in baseline): none
- Newly passing: not computed against the ran files only (baseline compare by name covered whole suite)
- Native wax built: yes (hello green, no build.log errors)
- Compiler packed: yes, wax1-20b8b0d78dcad09c (7.9M)
- Setup: 46 s; run: ~17 min
- NOT RUN: none
