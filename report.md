# Cloud landing suite: land-cloud-tool-read-10

## Setup warnings
none

- Branch: land-cloud-tool-read-10, 1b2a3a92, "test: the cloud's run of tool-read-10"; first parent dba34301; main f9d75711
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: checker_proof. Areas run: checker_proof (test/wax/test_checker_proof.sh). Complete.
- Baseline: f9d75711, 66 minutes old; baseline has no result for test_checker_proof.sh, so nothing to compare against.
- This run: wax tests: 6 ✓, 25 ✗, 0 ⊘ skipped in 1 tests, 3314 s
- Baseline: wax tests: 6771 ✓, 273 ✗, 22 ⊘ skipped in 504 tests, 13086 s (full suite)
- NEWLY FAILING (in baseline, now red): 0
- NEW (file not in baseline): 25 red lines, all in wax/test_checker_proof.sh. Examples (verbatim start):
  - Lean takes every module about the checker, no theorem left open: got ./library_loaded.said:library_loaded.lean:28:135: error: (kernel) declaration type mismatch, 'Language.Wasm.library_left_is._proof_1_4' has type, expected
  - a type the checker gives a term is one its rules give it...: got , expected type_of_right rests on Classical.choice, Quot.sound, propext
  - a declaration checked by itself is let in only where the rules license it...: got , expected declared_right rests on Classical.choice, Quot.sound, propext
  Pattern: Lean (kernel) rejects the generated library_loaded.lean, and the axiom-listing checks get empty output. These may be cloud toolchain related, not necessarily a branch regression.
- Newly passing: 0
- Native wax built: yes (hello green, 13 ✓ in 8 s)
- Compiler packed: yes (wax1-5b76599cdffcb270, 8.4M)
- Setup: toolchain script ran within one Bash call (under 10 min); run: about 55 minutes (3314 s)
