# Landing suite: land-cloud-item-by-one-comparison

## Setup warnings
none

Areas asked: build_contracts build_identity certificates checker_proof direct_run_proof_steps errors functions_calls indexing_page indexing_wanted int_page language_proof list lists lists_page loops map_helpers maps_page matching_lists native rules samples sorted texts theory theory_arithmetic theory_connectives theory_connectives_wanted theory_effects theory_effects_wanted theory_elaborate theory_elaborate_wanted theory_excluded_middle_wanted theory_induction theory_logic theory_measures theory_measures_wanted theory_nested theory_overloads theory_prelude_checked theory_prelude_checked_wanted theory_prelude_numbers theory_proof_steps theory_recursors_wanted theory_statements theory_statements_wanted theory_subtypes theory_subtypes_wanted theory_untyped theory_values theory_verify theory_verify_wanted verified_build 
Areas run: all 58 asked areas (57 result files + hello; areas-run, cloud-areas line present); NOT RUN: none

Branch: land-cloud-item-by-one-comparison 76cca93 — refactor: a list's item is read behind one comparison with the count
First parent: 336ac72; main: 336ac72
Baseline: 7293cbc, 58 minutes old (full suite): wax tests: 6429 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, 1
This run: wax tests: 1517 ✓, 155 ✗, 9 ⊘ skipped in 58 tests, 5578 s
Native wax built: yes (tree compiler built, hello 13 ✓); compiler packed: yes (7.3M). Setup 32 s, run 93 min.

## NEWLY FAILING (31, by name vs baseline; all in the proof/theory/checker/Lean areas)
- Lean takes every module about the checker, no theorem left open
- Lean takes every module, no theorem left open
- a checked declaration takes an id that is free or holds its promise, and what was declared before stays
- a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way
- a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels
- a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start
- a run that makes a constant at its first read ends as one that had it from the start
- a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them
- a variable all functions share, a constant kept from its first read and a text's bytes are compiled to what their forms mean
- equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from
- lists that are made, read, grown and written are compiled to what their forms mean
- no declaration keeps a promise that its type or its value rests on
- print and what it does with the memory it shares with the host are compiled to what their forms mean
- print passes a text's bytes and a line's end on to the host, all of them or the first ones and the program ends, whatever the host answers
- the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other
- the compiled kernel divides numbers of any size exactly, and the big ints add, multiply, divide toward zero and compare as ints do
- the compiled kernel gives a term its levels, a function type its first arguments and a free variable its value as the calculus says
- the compiled kernel keeps each int past the small ones once, at a place that stands for it
- the compiled kernel makes, adds, subtracts, multiplies and compares numbers of any size exactly, by the machine's own instructions alone
- the compiled kernel puts values into a term, takes names out of it and compares terms as the calculus says
- the compiled kernel's functions for ints past the machine's words add, multiply, divide and compare as ints
- the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license
- the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
- the kernel's emitted module, once loaded and started, has the store those calls begin with
- the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean
- the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean
- the quotients are let in only where the rules license them
- the runtime's own code does the int operations past a word for the program that shares its store, compares its texts and joins them
- this program's first statements, evaluated, end in a state these theorems start from
- types declared together, the recursor of each with them, are let in only where the rules license them
- what a declaration is said to rest on is each axiom reached from its type and its value, and no other
Examples with got text: 'Lean takes every module…': got ./trees.said:trees.lean:318:8: error: Invalid ⟨...⟩ notation
'a checked declaration takes an id…': got <empty>, expected added_told rests on Classical.choice, Quot.sound, propext

NEW (file absent from baseline): 0 counted
NEWLY PASSING: 0 among the tests that ran
