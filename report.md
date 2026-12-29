# Cloud landing suite: land-cloud-shipped-5
## Setup warnings
none

Branch: land-cloud-shipped-5 18999b52 "test: the cloud's run of shipped-5"; first parent 18a93b2b; main 6b051aa5
Areas asked: language_proof checker_proof laws_proof (from the commit's cloud-areas line)
Areas run: language_proof checker_proof laws_proof (all three result files hold ✓/✗ lines)
Baseline: d6b0483b, 39 minutes old; its summary: 6591 ✓, 281 ✗ in 502 tests (it holds no result lines of these three test files)
This run: wax tests: 54 ✓, 6 ✗, 0 ⊘ skipped in 3 tests, 4783 s; failed: wax/test_checker_proof.sh wax/test_laws_proof.sh 

NEWLY FAILING vs baseline: none by name that the baseline held; all 6 red lines are in test files the baseline lacks, so they are NEW:
NEW red lines by file: wax/test_checker_proof.sh 3, wax/test_laws_proof.sh 3, wax/test_language_proof.sh 0
✗ Lean takes every module about the checker, no theorem left open: got ./beginning.said:beginning.lean:38:69: error: Tactic `decide` proved that the proposition
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
✗ the kernel inside the shipped wax verify is the kernel of these theorems: each of its functions there is what its forms compile to, and whoever calls them in any order holds only what the rules license: got shipped_checker.lean:2:0: error: unknown module prefix 'shipped_parts', expected shipped_
✗ Lean takes every module, no theorem left open: got ./laws.said:laws.lean:9:0: error: the export holds no "+ (int, int) -> int", expected 
✗ each run that ends gives the value of the kernel's own function, so a proven law holds of any two runs: got laws.lean:9:0: error: the export holds no "+ (int, int) -> int"
✗ so do the finished calls of the emitted wasm: mirrored twice, a tree is the one it was: got laws_in_wasm is not checked: one before it failed, expected Agrees.answers rests on Classical.choice, Quot.sound, propext

Newly passing: 0 (language_proof 33 ✓, checker_proof 21 ✓ with 3 ✗, laws_proof 0 ✓ with 3 ✗)
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-45bcd936de6bb80b, 8.1M)
Setup: 35 s (toolchain). Run: 79 minutes.
