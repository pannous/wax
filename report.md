# Cloud landing suite: land-cloud-parts-in-modules

## Setup warnings
none

FAILING: 25 tests newly failing (both proof files, all their Lean-checked tests); hello green.

- Branch: land-cloud-parts-in-modules 5ba5a1c test: the emitted functions read in modules, the model's new pieces
- First parent: 43d9c07; origin/main: 3f03a70
- Areas asked: hello language_proof checker_proof (cloud-areas line). Areas run: hello language_proof checker_proof (all three ran)
- Baseline: 59eb03c, 2 hours old (full suite 6737 ✓, 273 ✗, 23 skipped in 504 tests)
- This run: wax tests: 37 ✓, 25 ✗, 0 ⊘ skipped in 3 tests, 2130 s; failed: wax/test_checker_proof.sh wax/test_language_proof.s
- Hello alone: 13 ✓, 0 ✗ in 10 s
- Native wax built: yes (hello ran with tree's compiler; no build.log errors seen). Compiler packed: yes (wax1-78aeb0b98b7d657f, 7.6M)
- Setup: 37 s; run: ~36 min (2130 s)
- NEW lines: 0. NOT RUN: none. Newly passing: 0.

## NEWLY FAILING (all passed in the baseline), first 300 chars
✗ Lean takes every module about the checker, no theorem left open: got ./kept_constants.said:kept_constants.lean:198:14: error: Type mismatch
✗ a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them: got , expected type_of_right rests on Classical.choice, Quot.sound, propext
✗ a checked declaration takes an id that is free or holds its promise, and what was declared before stays: got , expected added_told rests on Classical.choice, Quot.sound, propext
✗ a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way: got , expected declared_right rests on Classical.choice, Quot.sound, propext
✗ types declared together, the recursor of each with them, are let in only where the rules license them: got , expected inductive_declared_goes rests on Classical.choice, Quot.sound, propext
✗ the quotients are let in only where the rules license them: got , expected quotients_declared_goes rests on Classical.choice, Quot.sound, propext
✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from: got , expected equality_declared_made rests on Classical.choice, Quot.sound, propext
✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start: got , expected environment_started rests on Classical.choice, Quot.sound, propext
✗ a run that makes a constant at its first read ends as one that had it from the start: got , expected runs_like rests on Classical.choice, Quot.sound, propext
✗ this program's first statements, evaluated, end in a state these theorems start from: got , expected the program opens where the theorems start: true
✗ no declaration keeps a promise that its type or its value rests on: got , expected apart_from_is rests on Classical.choice, Quot.sound, propext
✗ what a declaration is said to rest on is each axiom reached from its type and its value, and no other: got , expected rests_on_is rests on Classical.choice, Quot.sound, propext
✗ a settled world that came by the rules is as the proof of its consistency asks: got , expected 'Language.Kernel.World.Came.quotient_kept' depends on axioms: [propext]
✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license: got , expected count_declared_made rests on Classical.choice, Quot.sound, propext
✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other: got , expected axioms_named_shown rests on Classical.choice, Quot.sound, propext
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got checker_in_wasm is not checked: one before it failed, expected program_compiles rests on Classical.choice, Quot.sound, propext
✗ Lean takes every module, no theorem left open: got ./accounts.said:accounts.lean:40:206: error: unsolved goals, expected 
✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap: got program_read is not checked: one before it failed, expected program_compiles rests on Classical.choice, Quot.sound, propext
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got , expected level_same_in_wasm rests on Classical.choice, Quot.sound, propext
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning is not checked: one before it failed, expected program_loaded rests on Classical.choice, Quot.sound, propext
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got printed is not checked: one before it failed
✗ print and what it does with the memory it shares with the host are compiled to what their forms mean: got , expected   bytes_placed(text) → int
✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got , expected   hashed(text, int) → int
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean: got , expected   trimmed(list<int>) → Magnitude
✗ a finished call of deposit's emitted wasm changes that account's balance by the amount and no other object: got accounts_compile rests on Classical.choice, Quot.sound, propext

Note: failures show Lean errors, e.g. accounts.lean:40:206 'unsolved goals' (language_proof) and kept_constants.lean:198:14 'Type mismatch' (checker_proof); others expect 'rests on Classical.choice, Quot.sound, propext' but got empty/different.
