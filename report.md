# wax landing suite: land-cloud-shipped-6
## Setup warnings
none

Branch: land-cloud-shipped-6 3132120a "test: the cloud's run of shipped-6"; first parent 1519dcfc; main 0e0eba41
Areas: from cloud-areas line. Areas asked: checker_proof language_proof laws_proof; Areas run: the same three (test_checker_proof.sh, test_language_proof.sh, test_laws_proof.sh)
Baseline: main test/results.txt 62516218, 4 hours old, summary: wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 9 (whole suite)
This run: wax tests: 17 ✓, 44 ✗, 0 ⊘ skipped in 3 tests, 2588 s; failed: w
Native wax built: hello green (13 ✓); compiler packed: yes (wax1-9cfaf0dc, 8.1M)
Setup 46 s; hello 10 s; run 2588 s (~43 min)

Main cause visible: the Lean-based checks fail in this sandbox, e.g. 'Lean takes every module, no theorem left open: got ./compiled.said:compiled.lean:3:0: error: unknown module prefix 'silent'' and many 'X is not checked: one before it failed' (cascade). Likely environmental/Lean toolchain, not necessarily the branch.

## NEWLY FAILING (43) test names; the baseline has all these as ✓ (or absent):
✗ Lean takes every module about the checker, no theorem left open
✗ Lean takes every module, no theorem left open
✗ a block the rules let in, of types with parameters and indices, one or several, is taken apart no further than its cases allow
✗ a block the rules let in, of types without parameters whose cases hold nothing or one value of it, is taken apart no further than the proof of its consistency asks
✗ a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way
✗ a finished call of code that stands for forms ends as the forms mean: a value, a raise or a trap
✗ a finished call of deposit's emitted wasm changes that account's balance by the amount and no other object
✗ a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels
✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start
✗ a run that makes a constant at its first read ends as one that had it from the start
✗ a settled world that came by the rules is as the proof of its consistency asks
✗ a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them
✗ a variable all functions share, a constant kept from its first read and a text's bytes are compiled to what their forms mean
✗ code that the checker accepts stands for its forms
✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from
✗ functions that join texts are compiled to what their forms mean
✗ functions that match an enum's cases, literals and cases inside cases, and build new ones are compiled to what their forms mean
✗ functions that match lists by their first and last items, with what is between them, and cases and nodes by the lists, texts and nodes in them are compiled to what their forms mean
✗ lists that are made, read, grown and written are compiled to what their forms mean
✗ loops, counted loops, break, continue, early returns, raises and % are compiled to what their forms mean
✗ no declaration keeps a promise that its type or its value rests on
✗ print and what it does with the memory it shares with the host are compiled to what their forms mean
✗ so do the finished calls of the emitted wasm: mirrored twice, a tree is the one it was
✗ so does what the kernel declares by itself, equality, true and false, the counts and the ints, where no promise waits
✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other
✗ the checker's emitted module, once loaded and started, has the store its calls begin with
✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license
✗ the emitted wasm of these functions, the library's own among them, is what their forms compile to
✗ the kernel inside the shipped wax verify is the kernel of these theorems: each of its functions there is what its forms compile to, and whoever calls them in any order holds only what the rules license
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with
✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap
✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean
✗ the parameters, the indices and the fields of a block the rules let in are of types with nothing supposed, no field of another type above the block
✗ the quotients are let in only where the rules license them
✗ the runtime's own code does the int operations past a word for the program that shares its store, compares its texts and joins them, and spells its ints
✗ this program's statements, evaluated, end in a state these theorems start from
✗ types declared together, the recursor of each with them, are let in only where the rules license them
✗ what a declaration is said to rest on is each axiom reached from its type and its value, and no other
✗ whoever calls these functions one after the other, in any order, and hands on what they were given, holds an environment that came of the empty world by licensed steps

## NEWLY PASSING in these areas: 22
✗ And.intro takes both proofs
✗ Exists eliminates into Prop only: its witness stays inside proofs
✗ False has no proof
✗ True has its proof
✗ a bool implies itself by the function giving its proof
✗ a call's proof may name a letter its arguments' types give
✗ a host operation does not unfold in a proof
✗ a law whose two sides compute to the same is Proved without a proof
✗ a law's proof is a function giving a proof for each value
✗ a proof by cases on its subject
✗ a proof by cases two patterns deep
✗ a proof decides no data
✗ a proof is never taken apart into data
✗ a proof is not taken out of an any
✗ a proof that two types are equal casts a value of one to the other
✗ a proof that uses an axiom is Proved and names what it rests on
✗ an exists is proved by its witness and a proof for it
✗ both of two propositions hold, a proof of each
✗ one of two propositions holds, a proof of it
✗ two proofs of one proposition are equal
