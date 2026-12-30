# Landing suite: land-cloud-new-seed-1230b

## Setup warnings
none

- Branch: land-cloud-new-seed-1230b af648dc7 "test: the new seed and its certificates"; first parent 2e4c941; origin/main 791055a
- Areas: cloud-areas line (asked: certificates hyperreal proof_refusals_wanted proposition_refusals_wanted reals roots self theory theory_arithmetic theory_verify wgsl ). Ran: certificates, proof_refusals_wanted, proposition_refusals_wanted, theory* (36 tests incl. theory_arithmetic, theory_verify), self, roots, reals, hyperreal, wgsl. Samples not asked.
- Baseline: 3813c600 (4 hours old) "wax full suite 6663 ✓, 275 ✗ in 503 tests"
- This run: wax tests: 748 ✓, 117 ✗, 1 ⊘ skipped in 36 tests, 3104 s
- NEWLY FAILING (by test name vs baseline): none (0)
- NEW lines (file not in baseline): none found
- Newly passing: 156 test names are red in the baseline and not here, but the baseline holds all 503 tests so that count is not restricted to the files that ran (names carry no file); only trust it as "nothing newly red".
- Red files in this run: proof_refusals_wanted, proposition_refusals_wanted, theory, theory_arithmetic, theory_connectives(_wanted), theory_effects(_wanted), theory_elaborate(_wanted), theory_excluded_middle_wanted, theory_induction, theory_logic, theory_overloads, theory_prelude_checked(_wanted), theory_recursors_wanted, theory_statements, theory_subtypes(_wanted), theory_untyped, theory_verify(_wanted); all red lines already red in baseline.
- Native wax built: hello green with the tree's compiler (no build.log errors reported). Compiler packed: yes (wax1-da807c7a791c1156, 7.7M).
- Setup: ~34 s toolchain; run ~52 min.
