# Cloud landing suite: land-cloud-index-position-2

## Setup warnings
none

Note: the triggering push was land-cloud-module-shares-library-2; per the instructions the newest unclaimed branch was taken instead.

- Branch: land-cloud-index-position-2, 767d054, "test: the language proof names index_where and index_of by the position they give"
- First parent: 5e9bb32; main: 08681e7
- Areas asked: (none) - whole suite. Areas run: whole suite (487 tests)
- Baseline: afa3b73 59 minutes ago
- Run summary: wax tests: 6000 ✓, 374 ✗, 20 ⊘ skipped in 487 tests, 7367 s
- Baseline summary: wax tests: 5997 ✓, 350 ✗, 20 ⊘ skipped in 486 tests, 7354 s
- Native wax built: yes (hello green, no build errors noted). Compiler packed: yes (wax1-a912a941510ece5d, 5.1M)
- Setup 36 s; run 7367 s (~123 min); 4 tests killed by the whole-test time cap (test_language_proof.sh among the slow ones)
- Samples: present in the checkout (ez_trees asset fetch logged)
- NEWLY FAILING: 28 (mostly the compiled-kernel/verify/language_proof family; likely timeouts/slow-box, not confirmed)
✗ Lean takes every module, no theorem left open
✗ a bound no hypothesis gives is not Proved
✗ a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels
✗ a path parameter takes the paths beside a text one
✗ a standalone wax runs a program and verifies a file with no seed folder beside it
✗ kind(t: text) := "text"
✗ print and what it does with the memory it shares with the host are compiled to what their forms mean
✗ print passes a text's bytes and a line's end on to the host, all of them or the first ones and the program ends, whatever the host answers
✗ refl proves what computes to the same
✗ the compiled kernel divides numbers of any size exactly, and the big ints add, multiply, divide toward zero and compare as ints do
✗ the compiled kernel gives a term its levels, a function type its first arguments and a free variable its value as the calculus says
✗ the compiled kernel keeps each int past the small ones once, at a place that stands for it
✗ the compiled kernel makes, adds, subtracts, multiplies and compares numbers of any size exactly, by the machine's own instructions alone
✗ the compiled kernel puts values into a term, takes names out of it and compares terms as the calculus says
✗ the compiled kernel's functions for ints past the machine's words add, multiply, divide and compare as ints
✗ the emitted wasm of these functions, the library's own among them, is what their forms compile to
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with
✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean
✗ the kernel's rules of universe levels are right: simplifying, a function type's level, comparing and equating levels
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean
✗ the runtime's own code does the int operations past a word for the program that shares its store, compares its texts and joins them
✗ wax verify gives each axiom and law its verdict, from any folder
✗ wax verify: a broken law shows its counterexample
✗ wax verify: a law nobody proved is Tested
✗ wax verify: a law over nat is proved by induction
✗ wax verify: an unproven law shows as Unproven

- NEWLY PASSING: 4
✗ a declared index holds the value counted its way
✗ a position meeting brackets is converted to an index
✗ arithmetic keeps a position a position
✗ each used as a value maps
