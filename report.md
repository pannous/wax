# Landing suite: land-cloud-proofs-on-stack-6

## Setup warnings
none

Branch: land-cloud-proofs-on-stack-6 e111d859 "trial: the Lean lines on the stack's last tip"; first parent 2a82ca46; main bad3e8ee
Areas: cloud-areas line present (hello language_proof checker_proof)
Areas asked: hello language_proof checker_proof
Areas run: hello language_proof checker_proof
Baseline: bad3e8ee, 2 hours ago (full suite); it holds no result lines for these three test files, so every red line here is NEW.
Summary: wax tests: 55 ✓, 7 ✗, 0 ⊘ skipped in 3 tests, 4311 s; failed: wax/test_checker_proof.sh wax/test_language_proof.sh
Baseline summary: 6438 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, 11197 s
Newly failing: none comparable (baseline has none of these files).
NEW red lines: wax/test_checker_proof.sh 2, wax/test_language_proof.sh 5 (hello 0):
✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:2:0: error: import followed failed, environment already contains 'Language.Kernel.onward' from maps, expected 
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
✗ Lean takes every module, no theorem left open: got ./beginning.said:beginning.lean:25:8: error: (kernel) declaration type mismatch, 'Language.Wasm.leaves_some' has type
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got level_same_in_wasm rests on Classical.choice, Quot.sound, propext
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning.lean:25:8: error: (kernel) declaration type mismatch, 'Language.Wasm.leaves_some' has type
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext
✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got   hashed(text, int) → int
Newly passing: 0
Native wax built: yes (hello green, no build.log errors noted)
Compiler packed: yes (wax1-0adda92fa21dd435, 7.8M)
Setup: 33 s; run: 72 min (4311 s)
