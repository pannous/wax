INCOMPLETE: indexing_note texts_page laws direct_run_proof_steps (no such test files in the tree; run.sh answered "no test of texts_page")

# Cloud landing suite: land-cloud-index-position-4

## Setup warnings
none

- Branch: land-cloud-index-position-4, 4f68fe5, "test: the language proof names an enum's index and index_of by the kind of number they give"
- First parent: 52e305a; origin/main: bfd78da
- Areas: from the commit's `cloud-areas:` line (not the whole suite).
- Areas asked: certificates direct_run_proof_steps indexing_note indexing_page language_proof laws lists loops numbers samples texts_page
- Areas run: language_proof indexing_page lists numbers loops certificates samples
- NOT RUN: indexing_note, texts_page, laws, direct_run_proof_steps (no test file or script by those names). Hello also ran: 13 ✓, 0 ✗.
- Baseline: bfd78da, 55 minutes old, "6024 ✓, 347 ✗, 20 ⊘ skipped in 486 tests" (full suite)
- This run: wax tests: 406 ✓, 9 ✗, 3 ⊘ skipped in 10 tests, 2503 s; failed: wax/test_language_proof.sh
- Newly failing: none against the baseline by name, but the baseline holds no line of wax/test_language_proof.sh, so all 9 reds are NEW (file by file: wax/test_language_proof.sh 9):
  - Lean takes every module, no theorem left open: got ./levels.said:levels.lean:1635:55: error: Type mismatch
  - the kernel's rules of universe levels are right: ...: got levels.lean:1635:55: error: Type mismatch
  - a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int: got , expected factorial_runs rests on Classical.choice, Quot.sound, propext
  - the emitted wasm of these functions, the library's own among them, is what their forms compile to: got , expected   -(int) → int
  - a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got terms.lean:13:34: error(lean.unknownIdentifier): Unknown identifier `module.program.places`
  - the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning is not checked: one before it failed
  - the kernel program's emitted main, called ...: got printed is not checked: one before it failed
  - the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got   hashed(text, int) → int
  - the library's big ints ... are compiled to what their forms mean: got   trimmed(list<int>) → Magnitude
- Samples folder present; samples and certificates had no red lines.
- Newly passing: 0
- Native wax built: yes. Compiler packed: yes (wax1-d2841e92ecd9f0c2, 5.1M).
- Setup: 37 s. Run: about 42 min.
- Note: land-cloud-exact-four was already claimed by another run, so it was skipped.
