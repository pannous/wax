# Cloud landing suite: land-cloud-language-proof-b73c11cd

## Setup warnings
none

- Branch: land-cloud-language-proof-b73c11cd, f022fa4, "test: the language's proof on main's kernel and seed"
- First parent: b73c11c; main: 32efa78
- Areas: from the commit's `cloud-areas:` line (hello language_proof checker_proof); not the whole suite. Areas asked: checker_proof, hello, language_proof. Areas run: the same three. Nothing is NOT RUN or INCOMPLETE.
- Baseline: main test/results.txt at 44ee516 (41 minutes old), "6417 ✓, 300 ✗ in 501 tests". It holds no result for test_language_proof.sh.
- This run: `wax tests: 57 ✓, 1 ✗, 0 ⊘ skipped in 3 tests, 4724 s`; failed: wax/test_language_proof.sh
- The runner flags it as a regression, red and not in test/reds.txt.

## Newly failing
- None against the baseline, by test name, for test files the baseline holds.

## NEW (test file the baseline does not hold): wax/test_language_proof.sh, 1 red line
✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean: got   trimmed(list<int>) → Magnitude

The other 30 checks in that file are green.

## Other results
- Newly passing: 0 in the files that ran. test_checker_proof.sh is green here (3 ✓ in its result file). The baseline lists checker_proof among its failures.
- Native wax built: yes. The tree's compiler built from the seed, and hello was green (13 ✓).
- Compiler packed: yes, wax1-d2cb7be4b508d004 in build.tar.xz (7.3M).
- Setup: about 5 minutes. Run: 4724 s (about 79 minutes), mostly Lean compiles.
