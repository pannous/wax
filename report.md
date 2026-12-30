# Landing suite: land-cloud-refused-function-unsaid-b

## Setup warnings
none

- Branch: land-cloud-refused-function-unsaid-b, 347a69f0, "test: refused-function-unsaid and the programs with proofs, never to land"
- First parent: bdb39dc1; main: 4fad6394
- Areas: cloud-areas line present (45 areas). Areas asked: check check_wanted checker_proof decidability direct_run_proof_steps hello law_runs laws_page laws_wanted samples subtype_laws theory theory_arithmetic theory_connectives theory_connectives_wanted theory_effects theory_effects_wanted theory_elaborate theory_elaborate_wanted theory_excluded_middle_wanted theory_induction theory_logic theory_measures theory_measures_wanted theory_nested theory_overloads theory_prelude_checked theory_prelude_checked_wanted theory_prelude_numbers theory_proof_steps theory_recursors_wanted theory_statements theory_statements_wanted theory_subtypes theory_subtypes_wanted theory_untyped theory_values theory_verify theory_verify_wanted verify_part_1 verify_part_2 verify_part_3 verify_part_4 verify_part_5 verify_part_6 . Areas run: all of them (none missing, none NOT RUN).
- Baseline: 7c8ef601 (3 hours old): 6620 ✓, 281 ✗, 23 ⊘ in 502 tests (full suite)
- This run: wax tests: 969 ✓, 121 ✗, 3 ⊘ skipped in 45 tests, 9995
- Native wax built: yes (tree's compiler built; hello green). Compiler packed: yes (wax1-42aa98e5b2e696c2, 7.8M).
- Setup 53 s; run 9995 s (~167 min).

## Newly failing (7)
- ✗ a host's operation giving a type that may be a proposition proves nothing: got "refused by proof\nrefused by proof", expected "refused by proof"
- ✗ verifies samples/laws/kitchensink.wax: got 137, expected 0
- ✗ verifies samples/storage/store.wax: got 1, expected 0
- ✗ verifies samples/errors/errors.wax: got 1, expected 0
- ✗ verifies samples/graphics/fluid_25d.wax: got 1, expected 0
- ✗ verifies samples/graphics/fluid_flame_mouse.wax: got 1, expected 0
- ✗ verifies lib/laws.wax: got 1 trial: lib/laws.wax line 38:63: refused by argument type: no LawTrial takes (() -> bool, list<text>)

(kitchensink exit 137 = killed, likely memory/time cap in the cloud.)
NEW lines (test file not in baseline): not separately computed.
Newly passing: 165 by name, but not restricted to the files that ran (baseline holds the whole suite), so inflated.
