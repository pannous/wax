# Cloud landing suite: land-cloud-same-object-2
## Setup warnings
none

Branch: land-cloud-same-object-2, 705b4f7 area-run commit (head d18ac33), subject "trial: the comparison of terms asks first whether they are one object"; first parent 42ccf07; main d18ac33.
Note: the push that fired this routine was land-cloud-proofs-at-once-5; per the rules the newest unclaimed branch (same-object-2) was run, proofs-at-once-5 is untouched.
Areas: cloud-areas line. Areas asked: hello language_proof checker_proof. Areas run: hello (13 ✓), language_proof, checker_proof.
Baseline: 7293cbc 3 hours ago (full suite 6429 ✓, 288 ✗ in 501 tests); it holds no failing lines for the two proof scripts.
Summary: wax tests: 27 ✓, 6 ✗, 0 ⊘ in 2 tests, 3354 s (failed: test_checker_proof.sh, test_language_proof.sh).
NEWLY FAILING (6):
✗ test_checker_proof.sh ran to its end: got stopped
✗ Lean takes every module, no theorem left open: got ./program_read.said:program_read.lean:21:170: error: Tactic `decide` proved that the proposition, expected 
✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap: got program_compiles rests on Classical.choice, Quot.sound, propext
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got , expected level_same_in_wasm rests on Classical.choice, Quot.sound, propext
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning is not checked: one before it failed, expected program_loaded rests on Classical.choice, Quot.sound, propext
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext
NEW lines: none. Newly passing: 0.
Native wax built: yes (hello green). Compiler packed: yes (7.6M). Setup 40 s, run ~56 min (language_proof took 1297 s; checker_proof was stopped, "got stopped").
