# Cloud landing suite: land-cloud-proofs-at-once-5

## Setup warnings
none

Branch: land-cloud-proofs-at-once-5, 97c04e1 "trial: the Lean lines on the stack with % asked for the negative remainder first"; first parent 31ec7f8; main 00c6397
Areas asked: hello language_proof checker_proof (from the commit's cloud-areas line); Areas run: hello language_proof checker_proof
Baseline: 7293cbc, 3 hours old: wax tests: 6429 ✓, 288 ✗ in 501 tests (it holds no red line of checker_proof or language_proof)
This run: wax tests: 40 ✓, 7 ✗, 0 skipped in 3 tests, 3640 s; failed: wax/test_checker_proof.sh wax/test_language_proof.sh

NEWLY FAILING (7, verbatim, first 300 chars):
- ✗ Lean takes every module, no theorem left open: got ./program_read.said:program_read.lean:21:170: error: Tactic `decide` proved that the proposition, expected 
- ✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got , expected level_same_in_wasm rests on Classical.choice, Quot.sound, propext
- ✗ test_checker_proof.sh exited 137
- ✗ test_checker_proof.sh ran to its end: got stopped after 41 minutes, guarded.sh: killed a runaway: it took 9.2 GB, past the cap of 9 GB. The tree took it together, no process past the cap alone (8 processes; the largest, 7.3 GB: lean -R . -o program_read.olean program_read.lean)
- ✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext
- ✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning is not checked: one before it failed, expected program_loaded rests on Classical.choice, Quot.sound, propext
- ✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap: got program_compiles rests on Classical.choice, Quot.sound, propext

NEW lines: none. Newly passing: 0 in these files.
Note: checker_proof was killed by guarded.sh after 41 min (tree took 9.2 GB, cap 9 GB; lean program_read.olean 7.3 GB), so the sandbox memory may be the cause of the checker_proof and language_proof reds; program_read.lean:21:170 also shows a 'decide' error.
Native wax built: hello was green (no native build errors noted). Compiler packed: yes (wax1-87c4a77543d638e8, 7.7M). Setup+hello: ~4087s total since toolchain start; run: ~61 min.
