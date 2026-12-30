# Landing suite: land-cloud-shipped-8

## Setup warnings
none

Branch land-cloud-shipped-8 @ 656c78c3: test: the cloud's run of shipped-8
First parent: unavailable (parent fetch failed, shallow clone). main: ef27dbc8
Areas asked: language_proof checker_proof laws_proof (cloud-areas line); Areas run: same three, all with result files
Baseline: e135642d (3 h old, full suite 6709 ✓, 273 ✗)
This run: wax tests: 38 ✓, 24 ✗, 0 ⊘ skipped in 3 tests, 7979 s; failed: wax/test_checker_proof.sh wax/test_language_proof.sh 

## Newly failing (24 red; 17 were ✓ in baseline, 7 not in baseline at all). Causes seen: Lean 'kept_constants.lean:200:7 Tactic split failed' and 'shipped_code.lean:8:35 Unknown identifier shipped.program.entries'; axiom checks (expected 'rests on Classical.choice, Quot.sound, propext' got empty).
Lean takes every module about the checker, no theorem left open
a block the rules let in is typed with nothing supposed, all that it holds, at levels no higher than the block, and names only what is declared
a block the rules let in, of types with parameters and indices, one or several, is taken apart no further than its cases allow
a block the rules let in, of types without parameters whose cases hold nothing or one value of it, is taken apart no further than the proof of its consistency asks
a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way
a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start
a recursor the rules license for such types is the one they are stated with, its type and what it computes to at each case
a run that makes a constant at its first read ends as one that had it from the start
a settled world that came by the rules is as the proof of its consistency asks
a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them
equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from
no declaration keeps a promise that its type or its value rests on
so does what the kernel declares by itself, equality, true and false, the counts and the ints, where no promise waits
the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other
the checker's emitted module, once loaded and started, has the store its calls begin with
the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license
the kernel inside the shipped wax verify is the kernel of these theorems: each of its functions there is what its forms compile to, and whoever calls them in any order holds only what the rules license
the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap
the quotients are let in only where the rules license them
this program's statements, evaluated, end in a state these theorems start from
types declared together, the recursor of each with them, are let in only where the rules license them
what a declaration is said to rest on is each axiom reached from its type and its value, and no other
whoever calls these functions one after the other, in any order, and hands on what they were given, holds an environment that came of the empty world by licensed steps

Newly passing: 0 counted
Native wax built: yes (hello 13 ✓). Compiler packed: yes (wax1-f03795427e1a77be). Setup 40 s; run 7979 s (~133 min).
