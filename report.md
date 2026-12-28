# Cloud landing suite: land-cloud-axioms-told

## Setup warnings
none

- Branch: land-cloud-axioms-told, 692b14f "test: a Lean module that finds too little memory beside another is built alone"; first parent fe78035; main 6899916
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: checker_proof hello. Areas run: checker_proof hello. Same, nothing missing.
- Baseline: 6899916 (4 hours old): wax tests: 6281 ✓, 310 ✗, 23 ⊘ skipped in 500 tests, 2. The baseline holds no result file for wax/test_checker_proof.sh, so its failures are NEW, not newly failing.
- This run: wax tests: 13 ✓, 14 ✗, 0 ⊘ skipped in 2 tests, 1393 s; failed: wax/test_checker_proof.sh
- hello: 13 ✓, 0 ✗ (8 s)
- NEWLY FAILING (in a file the baseline holds): none
- NEW red lines: 14, all wax/test_checker_proof.sh (hello is all green)
- Newly passing: 0
- Native wax built: yes, hello green. Compiler packed: yes (wax1-9836b6683d14, 7.1M)
- Setup 34 s; run about 23 min; checker_proof alone took 1385 s.

## NEW red lines (wax/test_checker_proof.sh)
✗ Lean takes every module about the checker, no theorem left open: got ./equality_shape.said:equality_shape.lean:2:0: error: unknown module prefix 'new_lists'
✗ a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them: got , expected type_of_right rests on Classical.choice, Quot.sound, propext
✗ a checked declaration takes an id that is free or holds its promise, and what was declared before stays: got , expected added_is rests on Classical.choice, Quot.sound, propext
✗ a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way: got , expected declared_right rests on Classical.choice, Quot.sound, propext
✗ types declared together, the recursor of each with them, are let in only where the rules license them: got , expected inductive_declared_goes rests on Classical.choice, Quot.sound, propext
✗ the quotients are let in only where the rules license them: got , expected quotients_declared_goes rests on Classical.choice, Quot.sound, propext
✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from: got , expected equality_declared_made rests on Classical.choice, Quot.sound, propext
✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start: got , expected environment_started rests on Classical.choice, Quot.sound, propext
✗ a run that makes a constant at its first read ends as one that had it from the start: got , expected runs_like rests on Classical.choice, Quot.sound, propext
✗ this program's first statements, evaluated, end in a state these theorems start from: got , expected the program opens where the theorems start: true
✗ no declaration keeps a promise that its type or its value rests on: got , expected apart_from_is rests on Classical.choice, Quot.sound, propext
✗ what a declaration is said to rest on is each axiom reached from its type and its value, and no other: got , expected rests_on_is rests on Classical.choice, Quot.sound, propext
✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license: got , expected count_declared_made rests on Classical.choice, Quot.sound, propext
✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other: got , expected axioms_named_shown rests on Classical.choice, Quot.sound, propext

The first one reads: "unknown module prefix 'new_lists'" (equality_shape.lean:2:0). The other 13 got empty output, so they look like a consequence of the Lean build failing.
