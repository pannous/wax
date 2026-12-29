# Cloud landing suite: land-cloud-proofs-at-once-6-without-names

## Setup warnings
none

Branch: land-cloud-proofs-at-once-6-without-names, 4368ac5, 'trial: the same with the new remainder'; first parent 8a576f7; origin/main bad3e8e
Areas: from cloud-areas line (not whole suite)
Areas asked: checker_proof hello language_proof 
Areas run: hello language_proof checker_proof (all three ran, each has a result file)
Baseline: bad3e8e, 3 hours old, 'wax full suite 6438 ✓, 288 ✗'; it holds NEITHER test_language_proof.sh NOR test_checker_proof.sh, so no comparison is possible.
Summary: wax tests: 55 ✓, 7 ✗, 0 ⊘ skipped in 3 tests, 4029 s (hello 13 ✓ 0 ✗)
Newly failing: none by comparison; all 7 ✗ are NEW (file not in baseline): test_checker_proof.sh 2, test_language_proof.sh 5:
- ✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:2:0: error: import followed failed, environment already contains 'Language.Kernel.onward' from maps, expected 
- ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
- ✗ Lean takes every module, no theorem left open: got ./beginning.said:beginning.lean:25:8: error: (kernel) declaration type mismatch, 'Language.Wasm.leaves_some' has type
- ✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got level_same_in_wasm rests on Classical.choice, Quot.sound, propext
- ✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning.lean:25:8: error: (kernel) declaration type mismatch, 'Language.Wasm.leaves_some' has type
- ✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext
- ✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got   hashed(text, int) → int
Newly passing: 0
Native wax built: hello green with the tree's compiler; compiler packed: yes (wax1-3f7ae20dac6ad51d, 7.8M)
Setup: 42 s; run: ~67 min
