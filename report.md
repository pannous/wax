# Cloud landing suite: land-cloud-shipped-7

## Setup warnings
none

- Branch: land-cloud-shipped-7, 7f36e68e "test: the cloud's run of shipped-7"; first parent 7d3b6f99; main 26442bab
- Areas: from the commit (`cloud-areas:`): language_proof checker_proof laws_proof
- Areas asked: language_proof checker_proof laws_proof; Areas run: the same three (laws_proof passed; hello also ran)
- Baseline: e135642d (2 hours old): 6709 ✓, 273 ✗ in 504 tests. It holds no result files for these three .sh tests, so they cannot be compared by name; their red lines are listed as new.
- This run: wax tests: 35 ✓, 3 ✗, 0 skipped in 3 tests, 8692 s

## Red (NEW: not in the baseline's result files)
- ✗ test_checker_proof.sh exited 137
- ✗ test_checker_proof.sh ran to its end: got stopped after 120 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 7200 s, last in: lean -R . -o shipped_code.olean shipped_code.lean
- ✗ (test_language_proof.sh) the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap: got program_compiles rests on Classical.choice, Quot.sound, propext

Newly passing: 0 (not comparable).
Native wax: the tree's own built (hello green, 13 ✓). Compiler packed: yes (wax1-f03795427e1a77be, 8.0M). Setup 36 s toolchain. Run about 145 min (checker_proof hit its 7200 s cap).
