# Cloud landing suite: land-cloud-tool-read-21

## Setup warnings
none

Areas asked: checker_proof (from the commit's cloud-areas line). Areas run: checker_proof (wax/test_checker_proof.sh).
Branch: land-cloud-tool-read-21, 0921ba33, "test: the cloud's run of tool-read-21"; first parent 6b81bcaa; main 99f347cc.
Baseline: 7b25a359 (3 minutes old at fetch): 6873 ✓, 275 ✗, 23 ⊘ in 508 tests. The baseline holds no line of test_checker_proof.sh, so the file is NEW to it.
Run summary: wax tests: 9 ✓, 24 ✗, 0 ⊘ skipped in 1 tests, 4931 s (82 min).
NEWLY FAILING (in a file the baseline holds): none.
NEW (test file absent from baseline): wax/test_checker_proof.sh: 24 ✗ lines (listed in /tmp/n.txt; e.g. "Lean takes every module about the checker, no theorem left open", "the shipped tool's module and forms: got missing, expected read"). Output shows wax refusing calls such as terms_made / program_typed in wax/prove/laws.wax and verify.wax.
NEWLY PASSING: 0 (comparison limited to the file that ran).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-effc936cdbeb41e6, 8.5M).
NOT RUN: none.
- ✗ Lean takes every module about the checker, no theorem left open
- ✗ a block the rules let in is typed with nothing supposed, all that it holds, at levels no higher than the block, and names only what is declared
- ✗ a block the rules let in, of types with parameters and indices, one or several, is taken apart no further than its cases allow
- ✗ a block the rules let in, of types without parameters whose cases hold nothing or one value of it, is taken apart no further than the proof of its consistency asks
- ✗ a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way
- ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
- ✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start
- ✗ a recursor the rules license for such types is the one they are stated with, its type and what it computes to at each case
- ✗ a run that makes a constant at its first read ends as one that had it from the start
- ✗ a world that came by the rules is as the proof of its consistency asks
- ✗ a world that came by the rules is settled, and its types with cases are listed in the order they came, each judged by the world it came into
- ✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from
- ✗ so does what the kernel declares by itself, equality, true and false, the counts and the ints, where no promise waits
- ✗ that store serves the kernel in the tool, and whoever calls the kernel's functions in the loaded tool, in any order, lets into its environment only what the rules license
- ✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other
- ✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license
- ✗ the kernel inside the shipped wax verify is the kernel of these theorems: each of its functions there is what its forms compile to, and whoever calls them in any order holds only what the rules license
- ✗ the library and then the tool are loaded, each start run to its end, and both are one module in one store
- ✗ the quotients are let in only where the rules license them
- ✗ the recursors made for a block the rules let in are those its types are stated with, and the world declares them so
- ✗ the shipped tool's module and forms
- ✗ this program's statements, evaluated, end in a state these theorems start from
- ✗ types declared together, the recursor of each with them, are let in only where the rules license them
- ✗ whoever calls these functions one after the other, in any order, and hands on what they were given, holds an environment that came of the empty world by licensed steps
