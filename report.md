# Cloud landing suite: land-cloud-proofs-at-once-3

## Setup warnings
none

- Branch: land-cloud-proofs-at-once-3 @ ca82c3b "test: the proofs proofs-at-once-3"; first parent ace89d2; main 336ac72
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: checker_proof hello language_proof. Areas run: checker_proof hello language_proof (complete).
- Baseline: 7293cbc, 21 minutes old: "wax full suite 6429 ✓, 288 ✗ in 501 tests". It holds no line of wax/test_checker_proof.sh or wax/test_language_proof.sh.
- Hello: 13 ✓, 0 ✗. This run: `wax tests: 29 ✓, 4 ✗, 0 ⊘ skipped in 2 tests, 4029 s`
- Newly failing vs baseline by name: none comparable (baseline holds no such lines)
- NEW lines (file not in baseline): 4 (test_checker_proof.sh 1, test_language_proof.sh 3), all reported by the run as regressions, red and not in test/reds.txt:
  - wax/test_checker_proof.sh: test_checker_proof.sh ran to its end
  - wax/test_language_proof.sh: print and what it does with the memory it shares with the host are compiled to what their forms mean
  - wax/test_language_proof.sh: the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean
  - wax/test_language_proof.sh: the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean
- Note: guarded.sh killed a runaway during the run (lean for program_read.lean, tree at 9.1 GB, cap 9 GB), which likely explains the checker_proof red (not verified); the run restarted it.
- Newly passing: 0
- NOT RUN: none
- Native wax built: yes (tree's compiler wax1-653a37281d0fc6da). Compiler packed: yes (/tmp/build.tar.xz, 7.7M).
- Setup 44 s; run about 67 min (4029 s).
