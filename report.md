# Landing suite: land-cloud-passed-over-2

## Setup warnings
none

- Branch: land-cloud-passed-over-2 @ 7e1bf90 "fix: a library's own file gets no note on a function it passes over"
- First parent: c7ef582; main: 2774006
- Areas: whole suite (no cloud-areas line). Areas asked: (none) / Areas run: all
- Baseline: 9a34e26 (2 hours ago) — 6057 ✓, 338 ✗, 20 ⊘ in 487 tests, 7132 s
- This run: 6083 ✓, 330 ✗, 20 ⊘ skipped in 488 tests, 7528 s
- Native wax built: hello green with the tree's compiler (no build.log errors noted)
- Compiler packed: yes (wax1-553f170646568bd8, 5.0M)
- Setup: 47 s; run: ~126 min (samples ran, test_samples.sh.txt present)

## NEWLY FAILING (2)
✗ a law computes through functions calling each other, reached through a third: got "hint: /home/user/wax/data/wax-tests/23852/mutual_third.wax line 1:47: the program's own odd does not take (int), so this calls the other:\n  odd(n: nat) as bool, line 2 of mutual_third.wax\n  odd(n: int) as bool, 
✗ a list of a subtype's values computes: got "hint: /home/user/wax/data/wax-tests/10426/strip_list.wax line 2:8: the program's own count does not take (list<int>), so this calls the other:\n  count(xs: list<nat>) as int, line 1 of strip_list.wax\n  count(x: T) as int, line 36 of lists.wax: law r: 

Both print 'hint: … the program's own odd/count does not take …, so this calls the other' for a library's own file (numbers.wax, lists.wax) — the very note this branch's commit means to silence.

## NEW lines: none

## NEWLY PASSING (10)
- ✗ JavaScript's constructor names the init
- ✗ Python's __init__ names the init
- ✗ a match that misses a case proves nothing
- ✗ a proof apart from its law proves it
- ✗ a proof in a module the program uses proves its law
- ✗ and gives its first operand when it is falsy
- ✗ it is the last result at the top level
- ✗ it is the last statement's value
- ✗ last_doubled = it * 2
- ✗ ⋁ and ∧ are or and and, ∧ binding tighter
