# Cloud landing suite: land-cloud-proofs-on-stack

FAILED: 2 of the 3 asked tests are red (checker_proof killed by guarded.sh at the 9 GB memory cap, exit 137; language_proof lost 9 checks after a Lean memory kill/restart).

## Setup warnings
none

- Branch: land-cloud-proofs-on-stack c177d24 "test: the language proofs on the after-tag stack"; first parent 7375ecc; main 581bf9b
- Areas: from cloud-areas line. Areas asked: checker_proof hello language_proof. Areas run: hello, language_proof, checker_proof (all ran).
- Baseline: d15daec, 3 hours old, full suite: 6429 ✓, 288 ✗ in 501 tests. The baseline holds no result lines for these two proof files, so every red line below counts as NEW.
- This run: 37 ✓, 10 ✗, 0 skipped in 3 tests, 2931 s (hello alone 13 ✓, 0 ✗)
- NEWLY FAILING / NEW (all 10):
  - ✗ Lean takes every module, no theorem left open
  - ✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels
  - ✗ print and what it does with the memory it shares with the host are compiled to what their forms mean
  - ✗ test_checker_proof.sh exited 137
  - ✗ test_checker_proof.sh ran to its end
  - ✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
  - ✗ the kernel's emitted module, once loaded and started, has the store those calls begin with
  - ✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap
  - ✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean
  - ✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean
- Likely cause: guarded.sh "killed a runaway: it took 9.0 GB, past the cap of 9 GB (largest: lean -R . -o program_read.olean program_read.lean, 7.0 GB)". The sandbox has 15 GB; a memory problem, not necessarily a logic regression.
- Newly passing: 0
- Native wax built: yes (hello green). Compiler packed: yes (/tmp/build.tar.xz, 7.7M)
- Setup: 41 s. Run: about 49 min.
