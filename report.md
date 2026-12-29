# Landing suite: land-cloud-shipped

## Setup warnings
none

- Branch: land-cloud-shipped 186bea04 "test: the kernel inside the shipped wax verify"; first parent 685c9ab0; main d75316ba
- Areas: from the commit's cloud-areas line: checker_proof language_proof
- Areas asked: checker_proof language_proof
- Areas run: checker_proof language_proof (both have result files)
- Baseline: e5305cbf, 4 hours old: wax tests: 6539 ✓, 287 ✗ in 502 tests
- This run: wax tests: 28 ✓, 5 ✗, 0 ⊘ skipped in 2 tests, 2975 s; failed: wax/test_checker_proof.sh wax/test_language_proof.sh
- Baseline holds neither test file, so all 5 red lines are NEW (checker_proof 1, language_proof 4). Newly failing against a baseline: none comparable. Newly passing: 0.

NEW red lines:
- ✗ test_checker_proof.sh ran to its end: got stopped  (guarded.sh: killed a runaway: it took 9.1 GB, past the cap of 9 GB; largest 7.3 GB: lean -R . -o program_part_4.olean program_part_4.lean)
- ✗ Lean takes every module, no theorem left open: got ./program_loaded.said:program_loaded.lean:156:14: error: Tactic `rfl` failed: The left-hand side, expected 
- ✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got , expected level_same_in_wasm rests on Classical.choice, Quot.sound, propext
- ✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got program_loaded rests on Classical.choice, Quot.sound, propext
- ✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext

- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-a7e3b3c92deb4b14, 7.9M)
- Setup: 37 s; run: about 50 min (2975 s)
