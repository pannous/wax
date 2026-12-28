INCOMPLETE: native
# Landing suite report: land-cloud-remainder-at-once

## Setup warnings
none

- Branch: land-cloud-remainder-at-once, 9f39433, "refactor: % and ÷ answer at once where the remainder is not negative"
- First parent: 581bf9b; origin/main: 581bf9b
- Areas: cloud-areas line present (not whole suite). Areas asked: 39 names; run 52 tests. test_native.sh not run (nothing under native/emit/format changed vs main) — not a failure of the run, but "native" was asked: NOT RUN: test_native.sh
- Baseline: d15daec, 3 hours old, full suite: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests
- This run: 1163 ✓, 135 ✗, 3 ⊘ skipped in 52 tests, 5209 s
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (7.3M)
- Setup: 58 s; run: 87 min

## NEWLY FAILING (18, by name; all in the theory/checker/proof tests)
✗ Lean takes every module about the checker, no theorem left open
✗ a checked declaration takes an id that is free or holds its promise, and what was declared before stays
✗ a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way
✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start
✗ a proof by a module's axioms turns no certificate down in the next run
✗ a proof by a used module's theorem that has a hypothesis is Proved and rests on nothing
✗ a run that makes a constant at its first read ends as one that had it from the start
✗ a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them
✗ an odd number leaves 1 over 2: a premise a != b splits into a < b and b < a
✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from
✗ no declaration keeps a promise that its type or its value rests on
✗ one more than twice a number is odd
✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other
✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license
✗ the quotients are let in only where the rules license them
✗ this program's first statements, evaluated, end in a state these theorems start from
✗ types declared together, the recursor of each with them, are let in only where the rules license them
✗ what a declaration is said to rest on is each axiom reached from its type and its value, and no other

Examples with got/expected:
✗ Lean takes every module about the checker, no theorem left open: got ./limbs.said:limbs.lean:44:19: error: no one function "euclidean (int, int, int, int, int) -> int"
✗ one more than twice a number is odd: got "twice_plus_one: refused by proof: by arithmetic: odd(x) is left to prove", expected "twice_plus_one: Proved"

(The run's '135 ✗' also includes the baseline's old reds.) NEW-file lines: none checked separately.
## NEWLY PASSING: 169 (e.g. numbers/global tests)
✗ ! Pure on an untyped function nothing calls is checked at each type its body takes
✗ ! Pure stands in the signature after the result type
✗ # sets a character safely
✗ & between two functions composes them in reading order
✗ (f|g)(x) is g(f(x))
✗ 0.3̅ * 3
✗ False has no proof
✗ To square_english a number: return it times it
✗ True has its proof
✗ [[1, 2], [3, [1, 5]]] find [1, x]
✗ a binder a∈ℕ is a: nat
✗ a block parameter's condition reads the list before it
✗ a bool relation's quotient is the one its joined proposition makes
✗ a built list equals the written one: bracketed
✗ a built list equals the written one: separated
✗ a by in a let proves the statement its name is declared
✗ a by names a law the program does not define
✗ a call's proof may name a letter its arguments' types give
✗ a chain of steps proves its statement, each step by its own law
✗ a check line's steps are done and the page's text compared
