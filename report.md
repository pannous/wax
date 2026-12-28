# Cloud landing suite: land-cloud-parts-typed-2

## Setup warnings
none

Branch: land-cloud-parts-typed-2 7748a0f test: the checker's proof with parts of texts; first parent 20b5c5e; main 6899916
Areas asked: hello checker_proof (cloud-areas line). Areas run: hello checker_proof. Not the whole suite.
Baseline: 6899916, 11 hours old; full suite 6281 ✓, 310 ✗ (holds no result for wax/test_checker_proof.sh)
This run: wax tests: 18 ✓, 9 ✗, 0 ⊘ skipped in 2 tests, 2669 s; failed: wax/test_checker_proof.sh 

Newly failing: none by name against baseline. NEW (test file absent from baseline): 9 ✗ in wax/test_checker_proof.sh:
✗ Lean takes every module about the checker, no theorem left open: got ./kept_constants.said:kept_constants.lean:198:14: error: Type mismatch
✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from: got , expected equality_declared_made rests on Classical.choice, Quot.sound, propext
✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start: got , expected environment_started rests on Classical.choice, Quot.sound, propext
✗ a run that makes a constant at its first read ends as one that had it from the start: got , expected runs_like rests on Classical.choice, Quot.sound, propext
✗ this program's first statements, evaluated, end in a state these theorems start from: got , expected the program opens where the theorems start: true
✗ no declaration keeps a promise that its type or its value rests on: got , expected apart_from_is rests on Classical.choice, Quot.sound, propext
✗ what a declaration is said to rest on is each axiom reached from its type and its value, and no other: got , expected rests_on_is rests on Classical.choice, Quot.sound, propext
✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license: got , expected count_declared_made rests on Classical.choice, Quot.sound, propext
✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other: got , expected axioms_named_shown rests on Classical.choice, Quot.sound, propext

Newly passing: 0
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-fbf96b9950ba117c, 6.9M).
Setup: 37 s. Run: ~45 min (checker_proof 2660 s).
