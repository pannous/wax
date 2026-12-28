# Cloud landing suite report

## Setup warnings
none

Branch: land-cloud-parts-in-modules-2 6192661 'test: the checker read in modules, and the consistency modules'; first parent 2e603c6; origin/main 581bf9b
Areas asked: hello language_proof checker_proof
Areas run: hello language_proof checker_proof (cloud-areas line, not whole suite)
Baseline: d15daec (3 hours old) – its summary: wax tests: 6429 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, 1. It holds no lines for test_checker_proof/test_language_proof, so all reds below are NEW (file-wise).
This run: wax tests: 38 ✓, 24 ✗, 0 ⊘ skipped in 3 tests, 3059 s; failed: wax/test_checker_proo

NEWLY FAILING (24, all in wax/test_checker_proof.sh and wax/test_language_proof.sh; Lean proofs say 'Application type mismatch' at followed.lean:33 / 'Function expected' at program_read.lean:61, and the axiom listings 'rests on Classical.choice, Quot.sound, propext' appear where empty was expected):
✗ Lean takes every module about the checker, no theorem left open
✗ Lean takes every module, no theorem left open
✗ a checked declaration takes an id that is free or holds its promise, and what was declared before stays
✗ a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels
✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start
✗ a run that makes a constant at its first read ends as one that had it from the start
✗ a settled world that came by the rules is as the proof of its consistency asks
✗ a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them
✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from
✗ no declaration keeps a promise that its type or its value rests on
✗ print and what it does with the memory it shares with the host are compiled to what their forms mean
✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other
✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with
✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap
✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean
✗ the quotients are let in only where the rules license them
✗ this program's first statements, evaluated, end in a state these theorems start from
✗ types declared together, the recursor of each with them, are let in only where the rules license them
✗ what a declaration is said to rest on is each axiom reached from its type and its value, and no other

Newly passing: 0
Native wax built: yes (hello green, 13 ✓); compiler packed: yes (wax1-78aeb0b98b7d657f, 7.6M)
Setup+hello: ~6 min approx; run: 51 min (3059 s)
