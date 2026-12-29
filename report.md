# Cloud landing suite: land-cloud-shipped-4

## Setup warnings
none

- Branch: land-cloud-shipped-4 c1cdfb7c, subject: test: the cloud's run of shipped-4; first parent: not available (shallow clone, deepen failed); main: 6b051aa5
- Areas asked: checker_proof language_proof laws_proof 
- Areas run: checker_proof language_proof laws_proof (cloud-areas line, not the whole suite)
- Baseline: c3c3cc1c 2 hours ago, 6568 ✓, 287 ✗ in 502 tests (holds none of the three proof test files)
- This run: wax tests: 29 ✓, 8 ✗, 0 ⊘ skipped in 3 tests, 3190 s; failed: wax/test_checker_proof.sh wax/test_language_proof.sh wax/test_laws_proof.sh 
- Native wax: installed wax used (hello green, 13 ✓); compiler packed: yes (wax1-b1b0531f19eb6ff4, 8.1M)
- Setup 43 s; run about 53 min. guarded.sh killed one restartable lean runaway (>9 GB, program_part_4.olean).

## NEW failing (test files not in baseline): 8 lines — checker_proof 1, language_proof 3, laws_proof 3 (+1 'Lean takes every module' in language_proof counted among them)
Newly failing vs baseline: none comparable (baseline holds no such file). Newly passing: 0.
```
✗ test_checker_proof.sh ran to its end: got stopped
✗ Lean takes every module, no theorem left open: got ./started.said:started.lean:43:4: error: `Language.Wasm.placed` has already been declared, expected 
✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got , expected level_same_in_wasm rests on Classical.choice, Quot.sound, propext
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got program_loaded is not checked: one before it failed
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext
✗ Lean takes every module, no theorem left open: got ./laws.said:laws.lean:9:0: error: the export holds no "+ (int, int) -> int", expected 
✗ each run that ends gives the value of the kernel's own function, so a proven law holds of any two runs: got laws.lean:9:0: error: the export holds no "+ (int, int) -> int"
✗ so do the finished calls of the emitted wasm: mirrored twice, a tree is the one it was: got laws_in_wasm is not checked: one before it failed, expected Agrees.answers rests on Classical.choice, Quot.sound, propext
```
First error of checker_proof: wax/core/analyze/modules.wax line 14:1: no standard library: no folder lib beside data/wax-tests/checker_proof.NNN or above it: use strsim
