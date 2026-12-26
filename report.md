# Cloud landing suite: land-cloud-value-in-a-type

## Setup warnings
none

- Branch: land-cloud-value-in-a-type, 6dd5f6c "test: a value in a type"; first parent 53b2fa1; main 36583ab
- Areas: whole suite (no cloud-areas line). Areas asked: (none); areas run: all (487 tests)
- Baseline: 2774006, 4 minutes old at fetch: 6055 ✓, 339 ✗, 20 ⊘ in 487 tests
- This run: 6045 ✓, 347 ✗, 20 ⊘ in 487 tests, 7853 s
- Native wax built: hello green with the tree's compiler (no build errors noted). Compiler packed: yes (wax1-8a1a38435a89a2f6, 5.0M)
- Setup/hello ≈ 10 min; run ≈ 131 min

## NEWLY FAILING (8)
✗ a proof by induction: got "double_even.wax line 4:31: a type may depend only on values the program computes without acting: law double_even(n: nat): Even(double(n)) := match n { zero => Even.zero; success …\n/home/user/wax/data/wax-tests/18577/double_even.wax line 5:9: this calls double_even (
✗ a type's own definitions are its instance, and sort computes with them: got "r: sort_computes.wax line 10:10: a type may depend only on values the program computes without acting: r: Equal(sort(Stack.item(color.green, Stack.item(color.red, Stack.empty))), Stac …", expected ""
✗ recursion on a list's rest's rest: got "r: pairs.wax line 5:10: a type may depend only on values the program computes without acting: r: Equal(pairs(Stack.item(nat.zero, Stack.item(nat.zero, Stack.item(nat.zero, St …", expected ""
✗ a proof by induction with the products bound: got "course_even.wax line 4:31: a type may depend only on values the program computes without acting: law double_even(n: nat): Even(double(n)) := match n { zero => Even.zero; success …\n/home/user/wax/data/wax-tests/18577/course_even.wax line 5:9: 
✗ a type whose value calls a types-library function computes: got "s: library_in_type.wax line 1:19: a type may depend only on values the program computes without acting: law s: Equal(int, sum([1, 2]), 3) := Equal.refl(int, 3)", expected "s: Proved"
✗ a law computes a generic function called at an optional type: got "picked: optional_type_argument.wax line 2:25: a type may depend only on values the program computes without acting: law picked: Equal(int?, pick(int?, 3), 3) := refl", expected "picked: Proved"
✗ a proof fits its statement at an equal value: got 0, expected 1
✗ the equality a proof was fitted by is named: got no, expected yes

NEW (test file absent from baseline): 0

## NEWLY PASSING: 0
