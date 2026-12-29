# Cloud landing suite: land-cloud-sessions-2

## Setup warnings
none

Branch: land-cloud-sessions-2, 6b2ecd9, test: a program and its library read as one, the checker's sessions down to wasm
First parent: c22a152; main: 6a12497
Areas: cloud-areas line present: checker_proof language_proof
Areas asked: checker_proof language_proof; Areas run: checker_proof language_proof (both ran)
Baseline: e5305cb (3 hours ago), full suite 6539 ✓, 287 ✗ in 502 tests. It holds no result for test_checker_proof.sh or test_language_proof.sh, so every red line below is NEW, not newly failing.
This run: wax tests: 17 ✓, 36 ✗, 0 ⊘ skipped in 2 tests, 2441 s
Native wax built: hello green (13 ✓). Compiler packed: yes (wax1-a7e3b3c92deb4b14, 7.9M). Setup 32 s, run about 41 min.
Newly failing: none comparable; NEW reds: test_checker_proof.sh 19, test_language_proof.sh 17. Newly passing: 0.

Likely cause (environmental): Lean says 'object file /opt/wax-toolchain/wasmpi/WasmPi.olean of module WasmPi does not exist'. The toolchain's wasmpi folder holds only LICENSE and WasmPi sources, with no built .olean. Most other reds are the downstream 'rests on Classical.choice, Quot.sound, propext' lines coming back empty or 'not checked: one before it failed'.

Red lines (first 300 chars):
✗ Lean takes every module about the checker, no theorem left open: got ./modules_joined.said:modules_joined.lean:3:0: error: object file '/opt/wax-toolchain/wasmpi/WasmPi.olean' of module WasmPi does not exist, expected 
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
✗ no declaration keeps a promise that its type or its value rests on: got , expected apart_from_is rests on Classical.choice, Quot.sound, propext
✗ what a declaration is said to rest on is each axiom reached from its type and its value, and no other: got , expected rests_on_is rests on Classical.choice, Quot.sound, propext
✗ a settled world that came by the rules is as the proof of its consistency asks: got , expected 'Language.Kernel.World.Came.quotient_kept' depends on axioms: [propext]
✗ a block the rules let in, of types without parameters whose cases hold nothing or one value of it, is taken apart no further than the proof of its consistency asks: got , expected 'Language.Kernel.LicensedBlock.links_right' depends on axioms: [propext, Quot.sound]
✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license: got , expected count_declared_made rests on Classical.choice, Quot.sound, propext
✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other: got , expected axioms_named_shown rests on Classical.choice, Quot.sound, propext
✗ the checker's emitted module, once loaded and started, has the store its calls begin with: got program_loaded is not checked: one before it failed, expected program_loaded rests on Classical.choice, Quot.sound, propext
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got checker_in_wasm is not checked: one before it failed, expected program_compiles rests on Classical.choice, Quot.sound, propext
✗ Lean takes every module, no theorem left open: got ./modules_joined.said:modules_joined.lean:3:0: error: object file '/opt/wax-toolchain/wasmpi/WasmPi.olean' of module WasmPi does not exist
✗ the runtime's own code does the int operations past a word for the program that shares its store, compares its texts and joins them, and spells its ints: got comparing_is rests on Classical.choice, Quot.sound, propext
✗ a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int: got , expected factorial_runs rests on Classical.choice, Quot.sound, propext
✗ the emitted wasm of these functions, the library's own among them, is what their forms compile to: got , expected   -(int) → int
✗ loops, counted loops, break, continue, early returns, raises and % are compiled to what their forms mean: got , expected loops_compile rests on Classical.choice, Quot.sound, propext
✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap: got program_read is not checked: one before it failed, expected program_compiles rests on Classical.choice, Quot.sound, propext
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got , expected level_same_in_wasm rests on Classical.choice, Quot.sound, propext
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got program_loaded is not checked: one before it failed
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got printed is not checked: one before it failed
✗ print and what it does with the memory it shares with the host are compiled to what their forms mean: got , expected   bytes_placed(text) → int
✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got , expected   hashed(text, int) → int
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean: got , expected   trimmed(list<int>) → Magnitude
✗ functions that match an enum's cases, literals and cases inside cases, and build new ones are compiled to what their forms mean: got , expected cases_compile rests on Classical.choice, Quot.sound, propext
✗ functions that join texts are compiled to what their forms mean: got , expected sentences_compile rests on Classical.choice, Quot.sound, propext
✗ a finished call of deposit's emitted wasm changes that account's balance by the amount and no other object: got , expected accounts_compile rests on Classical.choice, Quot.sound, propext
✗ lists that are made, read, grown and written are compiled to what their forms mean: got , expected squares_compile rests on Classical.choice, Quot.sound, propext
✗ a variable all functions share, a constant kept from its first read and a text's bytes are compiled to what their forms mean: got , expected shared_compile rests on Classical.choice, Quot.sound, propext
