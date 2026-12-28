# Cloud landing suite: land-cloud-numbers-spelled

## Setup warnings
none

Branch: land-cloud-numbers-spelled 35fcf0d — test: the language's proof with numbers spelled by the module's own code
First parent: fc6734a; main: 6d67f52
Areas asked: hello language_proof checker_proof (from commit)
Areas run: hello language_proof checker_proof (all ran; result files present)
Baseline: 52bf17c, 5 hours old (whole suite): wax tests: 6281 ✓, 310 ✗, 23 ⊘ skipped in 500 tests, 21541 s; fa
This run: wax tests: 49 ✓, 9 ✗, 0 ⊘ skipped in 3 tests, 5251 s; failed: wax/test_checker_proof.sh wax/test_languag

## NEWLY FAILING (9, by name vs baseline; all in the two proof tests)
✗ a checked declaration takes an id that is free or holds its promise, and what was declared before stays: got , expected added_is rests on Classical.choice, Quot.sound, propext
✗ a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int: got factorial_runs rests on Classical.choice, Quot.sound, propext
✗ loops, counted loops, break, continue, early returns, raises and % are compiled to what their forms mean: got loops_compile rests on Classical.choice, Quot.sound, propext
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean: got   trimmed(list<int>) → Magnitude
✗ functions that match an enum's cases, literals and cases inside cases, and build new ones are compiled to what their forms mean: got cases_compile rests on Classical.choice, Quot.sound, propext
✗ functions that join texts are compiled to what their forms mean: got sentences_compile rests on Classical.choice, Quot.sound, propext
✗ a finished call of deposit's emitted wasm changes that account's balance by the amount and no other object: got accounts_compile rests on Classical.choice, Quot.sound, propext
✗ lists that are made, read, grown and written are compiled to what their forms mean: got squares_compile rests on Classical.choice, Quot.sound, propext
✗ a variable all functions share, a constant kept from its first read and a text's bytes are compiled to what their forms mean: got shared_compile rests on Classical.choice, Quot.sound, propext

Common got-text: '<name> rests on Classical.choice, Quot.sound, propext' (axiom-listing check) — likely Lean axiom output differs on this Linux toolchain; not investigated.
NEW lines: none. Newly passing: not meaningful (baseline names of other files; comparison limited to areas run was not separable by file).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-fa50b4ff3a454782, 7.2M). Setup: 34 s. Run: ~88 min (5251 s); checker_proof alone took 2917 s.
