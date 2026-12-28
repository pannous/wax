# Cloud landing suite: land-cloud-proofs-at-once

## Setup warnings
none

- Branch: land-cloud-proofs-at-once a74b308 "test: the language proofs with ÷ and % at once, on the after-tag stack"; first parent e7f25ba; main 336ac72
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: hello language_proof checker_proof. Areas run: hello language_proof checker_proof (all ran).
- Baseline: d15daec, 3 hours ago (full suite, 6429 ✓, 288 ✗, 23 ⊘ in 501 tests). Baseline holds no ✗ for language_proof or checker_proof.
- This run: wax tests: 37 ✓, 10 ✗, 0 ⊘ skipped in 3 tests, 3525 s
- hello: green (13 ✓). Native wax built: yes (hello passed). Compiler packed: yes (wax1-653a37281d0fc6da, 7.7M).
- Setup 28 s; run ~59 min.

## Newly failing
guarded.sh killed a runaway: tree took 9.1 GB, past the 9 GB cap (largest 7.1 GB: lean -R . -o program_read.olean program_read.lean) — likely memory cap in the cloud sandbox, so the reds below may be resource-caused, not logic.
- ✗ test_checker_proof.sh exited 137
- ✗ test_checker_proof.sh ran to its end
- ✗ Lean takes every module, no theorem left open
- ✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels
- ✗ print and what it does with the memory it shares with the host are compiled to what their forms mean
- ✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
- ✗ the kernel's emitted module, once loaded and started, has the store those calls begin with
- ✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap
- ✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean
- ✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean
NEW lines: 10 (test_checker_proof.sh 2, test_language_proof.sh 8). Newly passing: 0.
