INCOMPLETE: kitchen (no test of that name exists; run.sh refuses it, so the other 40 areas were run)
# Cloud landing suite: land-cloud-index-position-5
## Setup warnings
none

- Branch: land-cloud-index-position-5 1143cfe — fix: laws compute with a new type's values as with its base's, `type Age < int` as an int
- First parent 4f68fe5; main 669f324
- Areas asked: alias_page certificates direct_run_proof_steps enum_page indexing_page kitchen language_proof laws_page proof_page samples subtype_laws subtype_page theory theory_arithmetic theory_connectives theory_elaborate theory_logic theory_nested theory_prelude_numbers theory_statements theory_subtypes theory_values theory_verify type_page types_own 
- Areas run: all asked except kitchen (41 tests run incl. hello-less set; samples ran, 0 red)
- Run: wax tests: 727 ✓, 127 ✗, 3 ⊘ skipped in 41 tests, 3907 s; failed: test_subtype_page.wax wax/test_language_proof.sh wax/test_theory.wax wax/test_theory_ari
- Baseline (main test/results.txt, 48 min old, 2774006): wax tests: 6055 ✓, 339 ✗, 20 ⊘ skipped in 487 tests, 6701 s; fai (whole suite; per-file restriction not possible, so newly-passing not computed)
- Native wax built / hello: green (13 ✓). Compiler packed: yes (build.tar.xz, 5.1M). Setup 31 s. Run 65 min.

## NEWLY FAILING (10 by test name; several are the same theory/lean/proof reds, some may be old reds under reworded names)
✗ Lean takes every module, no theorem left open: got ./terms.said:terms.lean:13:34: error(lean.unknownIdentifier): Unknown identifier `module.program.places`, expected 
✗ a bound no hypothesis gives is not Proved: got "certificates: 567 hit, 134 unasked, 0 kernel changed, 16 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
✗ a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int: got , expected factorial_runs rests on Classical.choice, Quot.sound, propext
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got terms.lean:13:34: error(lean.unknownIdentifier): Unknown identifier `module.program.places`
✗ test_subtype_page.wax compiled and ran
✗ the emitted wasm of these functions, the library's own among them, is what their forms compile to: got , expected   -(int) → int
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got printed is not checked: one before it failed
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning is not checked: one before it failed, expected terms_loaded rests on Classical.choice, Quot.sound, propext
✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got   hashed(text, int) → int
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean: got   trimmed(list<int>) → Magnitude

Note: test_subtype_page.wax fails with 'this case name reached here unbound: Score/Code/Harbor/Digit' — likely directly related to this commit (new types in case patterns).
NEW (test files not in baseline): test_alias_page, enum_page, indexing_page, laws_page, proof_page, subtype_page, type_page, types_own — 0 red except subtype_page (1).
