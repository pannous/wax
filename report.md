# Cloud landing suite report

## Setup warnings
none

Branch: land-cloud-hint-reading-not-taken f502f4f 'test: hint-reading-not-taken in the cloud'; first parent f9ef7ef; main bad3e8e
Areas asked: hello operators call_page block_page functions functions_calls overloading matching types samples (cloud-areas line)
Areas run: same (all 23 tests ran; every result file has ✓/✗ lines). NOT RUN: none
Baseline: ee3091e 8 minutes ago (full suite): wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11403 s; failed: test
wax tests: 533 ✓, 9 ✗, 3 ⊘ skipped in 23 tests, 1600 s; failed: test_functions_wanted.wax wax/test_operators_wante
NEWLY FAILING: none (all 9 red lines are also red on main's baseline)
NEW lines: none. Newly passing: none found among the files that ran.
Native wax built: yes (hello green). Compiler packed: yes (/tmp/build.tar.xz, 7.3M). Setup ~ 285 s incl hello; run ~27 min.

Reds (all pre-existing):
✗ To square_english a number: return it times it: got line 22:4: nothing defines square_english, neither the program nor the library: To square_english a number: return it times it, expected it compiles
✗ after to a definition head needs no parentheses: got line 18:72: no add_to takes (int, int); the nearest:, expected it compiles
✗ an English To definition, as to defines: got line 23:50: nothing defines square_english, neither as a function nor as a field of int: check("an English To definition, as to defines", square_english 3, 9), expected it compiles
✗ format brackets the reading taken inside a call's brackets once: got "square(x: int) as int := x * x\nprint(((square of 3) + \"a\"))", expected "square(x: int): int := x * x\nprint((square of 3) + \"a\")"
✗ a parameter of kind type takes a type, as one of Type does: got "/home/user/wax/data/wax-tests/30178/lower_type.wax line 2:7: no f takes (Type); the nearest:\n  f(a: type) as (a) -> a, line 1 of lower_type.wax\ndefine f(a: Type) to take them: print f(int)(3)", expected "3"
✗ a type named after a universe is that universe: got "/home/user/wax/data/wax-tests/30178/universe_alias.wax line 1:13: this gives Type(1), the type name says it gives Type: type kind = Type", expected "3"
✗ a program's own refl() replacing the language's word is refused, naming refl: got no, expected yes
✗ a program's own True := 0 replacing the language's word is refused, naming True: got no, expected yes
✗ a program's own case none, a word for ø, is refused, naming none: got no, expected yes
