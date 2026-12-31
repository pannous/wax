# Cloud landing suite: land-cloud-tool-read-7

## Setup warnings
none

Branch: land-cloud-tool-read-7, 6580caf, "test: the cloud's run of tool-read-7"; first parent 38f6403; origin/main bfd9009
Areas: cloud-areas line present (areas run, not the whole suite). Areas asked: checker_proof. Areas run: checker_proof (test/wax/test_checker_proof.sh). No INCOMPLETE.
Baseline: f9d7571 21 minutes ago (full suite 6771 ✓, 273 ✗ in 504 tests). It holds no result lines for test_checker_proof.sh except as ✓ for 14 of its names.
This run: wax tests: 6 ✓, 23 ✗, 0 ⊘ skipped in 1 tests, 3197 s; failed: wax/test_checker_proof.sh 

## NEWLY FAILING (✓ in baseline, ✗ now): 14, the first being the Lean check whose error is: (kernel) declaration type mismatch, 'Language.Wasm.library_left_is._proof_1_4' ...
✗ Lean takes every module about the checker, no theorem left open: got ./library_loaded.said:library_loaded.lean:28:135: error: (kernel) declaration type mismatch, 'Language.Wasm.library_left_is._proof_1_4' has type, expected 
✗ a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them: got , expected type_of_right rests on Classical.choice, Quot.sound, propext
✗ a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way: got , expected declared_right rests on Classical.choice, Quot.sound, propext
✗ types declared together, the recursor of each with them, are let in only where the rules license them: got , expected inductive_declared_goes rests on Classical.choice, Quot.sound, propext
✗ the quotients are let in only where the rules license them: got , expected quotients_declared_goes rests on Classical.choice, Quot.sound, propext
✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from: got , expected equality_declared_made rests on Classical.choice, Quot.sound, propext
✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start: got , expected environment_started rests on Classical.choice, Quot.sound, propext
✗ so does what the kernel declares by itself, equality, true and false, the counts and the ints, where no promise waits: got , expected laws_ready_first rests on Classical.choice, Quot.sound, propext
✗ whoever calls these functions one after the other, in any order, and hands on what they were given, holds an environment that came of the empty world by licensed steps: got , expected Serves.call rests on Classical.choice, Quot.sound, propext
✗ a run that makes a constant at its first read ends as one that had it from the start: got , expected runs_like rests on Classical.choice, Quot.sound, propext
✗ this program's statements, evaluated, end in a state these theorems start from: got , expected the program opens where the theorems start: true
✗ a settled world that came by the rules is as the proof of its consistency asks: got , expected 'Language.Kernel.World.Came.quotient_kept' depends on axioms: [propext]
✗ a block the rules let in, of types without parameters whose cases hold nothing or one value of it, is taken apart no further than the proof of its consistency asks: got , expected 'Language.Kernel.LicensedBlock.links_right' depends on axioms: [propext, Quot.sound]
✗ a block the rules let in, of types with parameters and indices, one or several, is taken apart no further than its cases allow: got , expected 'Language.Kernel.LicensedBlock.pattern_far' depends on axioms: [propext, Classical.choice, Quot.sound]
✗ a block the rules let in is typed with nothing supposed, all that it holds, at levels no higher than the block, and names only what is declared: got , expected 'Language.Kernel.LicensedBlock.headers_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
✗ a recursor the rules license for such types is the one they are stated with, its type and what it computes to at each case: got , expected 'Language.Kernel.Making.Right.rule' depends on axioms: [propext, Classical.choice, Quot.sound]
✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license: got , expected count_declared_made rests on Classical.choice, Quot.sound, propext
✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other: got , expected axioms_named_shown rests on Classical.choice, Quot.sound, propext
✗ the checker's emitted module, once loaded and started, has the store its calls begin with: got program_loaded is not checked: one before it failed, expected program_loaded rests on Classical.choice, Quot.sound, propext
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
✗ the kernel inside the shipped wax verify is the kernel of these theorems: each of its functions there is what its forms compile to, and whoever calls them in any order holds only what the rules license: got shipped_checker is not checked: one before it failed, expected shipped_compiles rests on 
✗ the library and then the tool are loaded, each start run to its end, and both are one module in one store: got library_left_is rests on Classical.choice, Language.Wasm.library_left_is._proof_1_11, Language.Wasm.library_left_is._proof_1_4, Language.Wasm.library_left_is._proof_1_6, Language.Wasm.l
✗ that store serves the kernel in the tool, and whoever calls the kernel's functions in the loaded tool, in any order, lets into its environment only what the rules license: got shipped_loaded is not checked: one before it failed

NEW (names the baseline lacks) in test_checker_proof.sh: 9. Remaining 14 of the 23 reds were ✓ in baseline.
NEWLY PASSING: 0 (the 6 ✓ were ✓ in baseline too)

Native wax built: hello green on the installed toolchain, tree compiler built. Compiler packed: yes (wax1-5b76599cdffcb270, 8.3M). Setup 42 s. Run 3197 s (~53 min); the 'rests on Classical.choice...' reds follow the failing Lean build of the library_loaded module (declaration type mismatch).
