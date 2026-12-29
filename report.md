# Landing suite: land-cloud-proofs-at-once-7
## Setup warnings
none

Branch land-cloud-proofs-at-once-7 @ 9c591fd "trial: the same with the new remainder"; first parent 8a576f7; main bad3e8e.
Areas asked: hello language_proof checker_proof functions (areas run, from cloud-areas line). Areas run: same 8 test files (hello, language_proof, checker_proof, functions_*).
Baseline: ee3091e 17 minutes ago (full suite, 6444 ✓, 289 ✗).
Summary: wax tests: 308 ✓, 6 ✗, 0 ⊘ in 8 tests, 5660 s.
NEWLY FAILING (names not red in baseline):
- ✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:2:0: error: import followed failed, environment already contains 'Language.Kernel.onward' from maps
- ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
- ✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]
Other 3 reds (square_english / add_to in test_functions_wanted) are also red in baseline.
NEW lines: 0. Newly passing among ran files: none found (the 284 from a raw comparison are baseline reds of files not run).
Native wax built: not checked separately; hello green. Compiler packed: yes (7.8M). Setup 49 s; run ~94 min (5660 s).
Note: the claim push said "Everything up-to-date", so another run may have claimed the same branch concurrently.
