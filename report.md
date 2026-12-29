# Cloud landing suite: land-cloud-proofs-on-stack-5

## Setup warnings
none

Branch: land-cloud-proofs-on-stack-5, c824d9a, "trial: the Lean lines on the stack"; first parent 9bf3397; main 00c6397.
Areas: from the commit (cloud-areas: hello language_proof checker_proof). Areas asked = areas run (hello, language_proof, checker_proof).
Baseline: bad3e8e (26 min old) full suite 6438 ✓, 288 ✗ in 501 tests.
This run: wax tests: 40 ✓, 7 ✗, 0 ⊘ skipped in 3 tests, 4094 s.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-a4d534df43fc4d88, 7.7M).

## NEWLY FAILING (7, none of them red in the baseline)
- test_checker_proof.sh exited 137
- test_checker_proof.sh ran to its end: got stopped after 47 minutes, guarded.sh: killed a runaway: it took 9.0 GB, past the cap of 9 GB ... (the largest, 7.1 GB: lean -R . -o program_read.olean program_read.lean)
- Lean takes every module, no theorem left open: got ./program_read.said:program_read.lean:21:170: error: Tactic `decide` proved that the proposition, expected
- the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap: got program_compiles rests on Classical.choice, Quot.sound, propext
- a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got , expected level_same_in_wasm rests on Classical.choice, Quot.sound, propext
- the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning is not checked: one before it failed, expected program_loaded rests on Classical.choice, Quot.sound, propext
- the kernel program's emitted main, called in the store ... : got program_says rests on Classical.choice, Quot.sound, propext

NEW lines: 0. Newly passing: 0.
Setup: see /tmp/toolchain.txt (42 lines); run 68 min.
