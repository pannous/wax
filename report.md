# Cloud landing suite: land-cloud-copies

## Setup warnings
none

Branch land-cloud-copies 1b60c569 'test: the shipped tool's functions read with several copies'; first parent f7a04f23; main 6fb54f55.
Areas: cloud-areas line present: checker_proof language_proof. Areas asked: checker_proof language_proof. Areas run: checker_proof language_proof (test_checker_proof.sh, test_language_proof.sh). Nothing in NOT RUN.
Baseline: e5305cbf (4 hours ago) 6539 ✓, 287 ✗ in 502 tests. This run: wax tests: 18 ✓, 35 ✗, 0 ⊘ skipped in 2 tests, 2550 s.

NEWLY FAILING: 35 lines (baseline holds no ✗ for these; its ✓ lines show e.g. 'Lean takes every module, no theorem left open' passing). Likely environmental: the Lean checks fail with "object file '/opt/wax-toolchain/wasmpi/WasmPi.olean' of module WasmPi does not exist" (toolchain gap in the cloud sandbox), and the other emitted-wasm/proof lines are red in the same two files, all 35 listed below (names):
✗ Lean takes every module about the checker, no theorem left open
✗ Lean takes every module, no theorem left open
✗ a block the rules let in, of types without parameters whose cases hold nothing or one value of it, is taken apart no further than the proof of its consistency asks
✗ a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way
✗ a finished call of deposit's emitted wasm changes that account's balance by the amount and no other object
✗ a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels
✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start
✗ a run that makes a constant at its first read ends as one that had it from the start
✗ a settled world that came by the rules is as the proof of its consistency asks
✗ a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them
✗ a variable all functions share, a constant kept from its first read and a text's bytes are compiled to what their forms mean
✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from
✗ functions that join texts are compiled to what their forms mean
✗ functions that match an enum's cases, literals and cases inside cases, and build new ones are compiled to what their forms mean
✗ lists that are made, read, grown and written are compiled to what their forms mean
✗ loops, counted loops, break, continue, early returns, raises and % are compiled to what their forms mean
✗ no declaration keeps a promise that its type or its value rests on
✗ print and what it does with the memory it shares with the host are compiled to what their forms mean
✗ so does what the kernel declares by itself, equality, true and false, the counts and the ints, where no promise waits
✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other
✗ the checker's emitted module, once loaded and started, has the store its calls begin with
✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license
✗ the emitted wasm of these functions, the library's own among them, is what their forms compile to
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with
✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap
✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean
✗ the quotients are let in only where the rules license them
✗ this program's statements, evaluated, end in a state these theorems start from
✗ types declared together, the recursor of each with them, are let in only where the rules license them
✗ what a declaration is said to rest on is each axiom reached from its type and its value, and no other
✗ whoever calls these functions one after the other, in any order, and hands on what they were given, holds an environment that came of the empty world by licensed steps

NEW lines (test file absent from baseline): none determinable; NEWLY PASSING: 0
Native wax built: hello green (13 ✓, 9 s). Compiler packed: yes (wax1-a7e3b3c92deb4b14, 7.9M). Setup: 55 s. Run: ~43 min.
