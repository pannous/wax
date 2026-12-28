# Cloud landing suite: land-cloud-simplify-ranges

## Setup warnings
none

RED: kernel refuses types-module functions in the prover tests (≈650 reds, mostly theory_*), see below.

- Branch: land-cloud-simplify-ranges fe580bd "fix: the widened types keep their optional items"; first parent d4a3946; main 6d67f52
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: /tmp/asked.txt (45 areas); run: 61 test files (areas plus their *_wanted siblings).
- Baseline: main test/results.txt, commit 6899916, 13 hours old, whole suite: 6281 ✓, 310 ✗, 23 ⊘ in 500 tests.
- This run: 1111 ✓, 658 ✗, 6 ⊘ skipped in 61 tests, 4251 s (about 71 min). Hello green (13 ✓).
- Failing test files: test_effects_wanted, cli_wanted, direct_run_proof_steps, effects, effects_refusals_wanted, language_proof.sh, native.sh and about 28 theory_* files (theory_verify 206, theory_elaborate 98, theory_subtypes 48 …).
- Cause (from the red lines): "the kernel refuses what typing made of this function: refused by argument type: x is a ·count, and ·count.recursor[1]…" at wax/types/floats.wax line 16 (435 lines), wax/types/words.wax line 36 (416), texts.wax 276, big.wax 69, kernel/magnitude.wax 111 (43 each). Presumably the branch's change to ranges/optional types makes the prover's kernel reject typing of int ranges/recursion in the types module; the baseline has only test_theory_verify failing among theory tests.
- NEWLY FAILING by test-name (file-agnostic comparison): 517 (e.g. "Prop is a Type", "Type is a Type(1)", "Decidable is data", "Lean takes every module, no theorem left open", "2 + 2 == 4 by computing"); NEWLY PASSING: 172 by this comparison, but mostly baseline lines of files not run, so unreliable. The files are in results.txt.
- NEW lines: not separately counted (file-agnostic).
- Native wax built: yes (tree's wax1 built; hello green). Compiler packed: yes (5.8M).
- Setup took about 5 min (toolchain), run 71 min.
