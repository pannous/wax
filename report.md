# Cloud landing suite: land-cloud-digits-read

## Setup warnings
none

Branch: land-cloud-digits-read  64350d1  test: the language's proof
First parent: 8dd428e; main: 6899916
Areas asked: hello language_proof (cloud-areas line in the commit); Areas run: hello language_proof (both have result files). Not the whole suite.
Baseline: main test/results.txt, 6899916, 11 hours ago (a full-suite run whose census timed out)
Summary: wax tests: 30 ✓, 14 ✗, 0 ⊘ skipped in 2 tests, 1205 s; failed: wax/test_language_proof.sh 
Baseline summary (whole suite): 6281 ✓, 310 ✗, 23 ⊘ in 500 tests
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-fbf96b9950ba117c, 6.9M). Setup 27 s. Run 1205 s (about 20 min).

## Newly failing by name: 14, all in wax/test_language_proof.sh (hello is all green)
The baseline holds test_language_proof.sh only as 'exited 137' and 'ran to its end: stopped after 60 minutes, guarded.sh' (lean runaway), plus 3 Lean/kernel reds whose names differ from this branch's tests (the branch renames/adds them). So none of the 14 names match the baseline: all count as NEW by name, and the baseline's own result there was red too.

✗ Lean takes every module, no theorem left open: got ./printed.said:printed.lean:64:8: error: (kernel) declaration type mismatch, 'Language.Kernel.says_is' has type
✗ a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int: got factorial_runs rests on Classical.choice, Quot.sound, propext
✗ loops, counted loops, break, continue, early returns, raises and % are compiled to what their forms mean: got loops_compile rests on Classical.choice, Quot.sound, propext
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got , expected terms_compile rests on Classical.choice, Quot.sound, propext
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning is not checked: one before it failed, expected terms_loaded rests on Classical.choice, Quot.sound, propext
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got printed.lean:64:8: error: (kernel) declaration type mismatch, 'Language.Kernel.says_is' has type
✗ print and what it does with the memory it shares with the host are compiled to what their forms mean: got , expected   bytes_placed(text) → int
✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got , expected   hashed(text, int) → int
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean: got , expected   trimmed(list<int>) → Magnitude
✗ functions that match an enum's cases, literals and cases inside cases, and build new ones are compiled to what their forms mean: got cases_compile rests on Classical.choice, Quot.sound, propext
✗ functions that join texts are compiled to what their forms mean: got sentences_compile rests on Classical.choice, Quot.sound, propext
✗ a finished call of deposit's emitted wasm changes that account's balance by the amount and no other object: got accounts_compile rests on Classical.choice, Quot.sound, propext
✗ lists that are made, read, grown and written are compiled to what their forms mean: got squares_compile rests on Classical.choice, Quot.sound, propext
✗ a variable all functions share, a constant kept from its first read and a text's bytes are compiled to what their forms mean: got shared_compile rests on Classical.choice, Quot.sound, propext

Newly passing: 0 for these files. NOT RUN: none.
