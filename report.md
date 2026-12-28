# Cloud landing suite: land-cloud-axioms-shown
## Setup warnings
none

- Branch: land-cloud-axioms-shown fe78035 test: the checker's theorems over the kernel that types each text operation
- First parent: 7fb6bce; main: 6899916
- Areas: cloud-areas line (not whole suite)
- Areas asked: checker_proof hello language_proof own_promise text_row 
- Areas run: checker_proof hello language_proof own_promise text_row (complete)
- Baseline: 6899916, 3 hours old (full suite 6281 ✓, 310 ✗); it holds none of these 5 test files' results, so every red line below is NEW
- Summary: wax tests: 58 ✓, 14 ✗, 0 ⊘ skipped in 5 tests, 3366 s; failed: wax/test_checker_proof.sh
- NEW red lines by file: wax/test_checker_proof.sh 14 (all 14 of its checks); every other file green
- Newly failing vs baseline by name: none comparable (file absent from baseline)
- Native wax built: yes (hello green). Compiler packed: yes (7.1M). Setup 38 s; run 56 min

## First red line (all 14 of checker_proof are red)
✗ Lean takes every module about the checker, no theorem left open: got ./equality_shape.said:equality_shape.lean:2:0: error: unknown module prefix 'new_lists'
Other checks got empty output where 'X rests on Classical.choice, Quot.sound, propext' was expected; probably the same Lean cause: 'unknown module prefix' for modules new_lists, depending, mapped, firing (the module the Lean files import is not found, perhaps a LEAN_PATH or build-order issue on Linux, or an import missing from the branch).
