# Cloud landing suite: land-cloud-simplify-ends

## Setup warnings
none

- Branch: land-cloud-simplify-ends, 3202ccc, "chore: the changed lines laid out as wax format gives them"
- First parent d321634; main 6d67f52
- Areas: from the commit's cloud-areas line (Areas asked: certificates cli direct_run_proof_steps effects effects_wanted enum_page equality_page functions_calls functions_returns interpolation json laws_page library lists lists_page maps_page matching native optional_page own_words packages pattern_matching_page proof_page reflection_page rules samples string_page texts theory theory_arithmetic theory_effects theory_induction theory_measures theory_nested theory_overloads theory_statements theory_values theory_verify usage use_page ); Areas run: the same list (71 tests)
- Baseline: 6899916 (13 hours ago), whole suite: 6281 ✓, 310 ✗, 23 ⊘ in 500 tests
- This run: 1024 ✓, 60 ✗, 0 ⊘ in 71 tests, 579 s
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (wax1-c97f30d07e8f46cf, 7.1M)
- Setup 34 s; run about 10 min
- Newly passing: 305 (most are baseline reds of tests outside this run's areas); newly failing by name: 57

## Likely environment cause (not the branch)
- 6 lib/*.wax 'verifies' reds: verifier exited 127: scripts/lib/wax-beside.sh: line 244: : command not found
- test_usage/packages reds: wax: no module at .../bin/wax-seed/fetch.wasm
- many test_theory*.wax / test_*.wax 'compiled and ran' reds (see below); baseline lines differ in detail text, so the name compare may over-count

## NEWLY FAILING (by name, first 300 chars)
✗ test_pattern_matching_page.wax compiled and ran
✗ test_certificates.sh exited 1
✗ a module used by its path and by its dotted name is one module: got "", expected "42"
✗ test_cli.wax compiled and ran
✗ test_cli_wanted.wax compiled and ran
✗ test_direct_run_proof_steps.wax compiled and ran
✗ test_effects.wax compiled and ran
✗ test_effects_refusals_wanted.wax compiled and ran
✗ test_interpolation.wax compiled and ran
✗ lib/classical.wax verifies: got verifier exited 127: /home/user/wax/scripts/lib/wax-beside.sh: line 244: : command not found
✗ lib/logic.laws.wax verifies: got verifier exited 127: /home/user/wax/scripts/lib/wax-beside.sh: line 244: : command not found
✗ lib/logic.proof.wax verifies: got verifier exited 127: /home/user/wax/scripts/lib/wax-beside.sh: line 244: : command not found
✗ lib/logic.wax verifies: got verifier exited 127: /home/user/wax/scripts/lib/wax-beside.sh: line 244: : command not found
✗ lib/math.laws.wax verifies: got verifier exited 127: /home/user/wax/scripts/lib/wax-beside.sh: line 244: : command not found
✗ lib/text.laws.wax verifies: got verifier exited 127: /home/user/wax/scripts/lib/wax-beside.sh: line 244: : command not found
✗ test_matching.wax compiled and ran
✗ test_native.sh exited 1
✗ a run fetches its packages and theirs, the highest version: got , expected fetched colors: colors@1.10.0
✗ a run again fetches nothing: got wax: no module at /home/user/wax/data/wax-tests/wax1-c97f30d07e8f46cf/bin/wax-seed/fetch.wasm, expected 1.10.0 shade
✗ the record is the fetch's own, with the commit: got  , expected colors@1.10.0 86f6e1252c8ad9fa893a9c0dda90e16ba5cc5689
✗ a pin of another version than the one there is refused: got , expected pins colors 1.2.0 holds colors@1.10.0
✗ a pinned version is fetched: got , expected 1.2.0 shade
✗ a version in the use line is refused: got , expected pin it in packages.wax
✗ a name the registry has not is refused at its line: got , expected no package nosuchpackage
✗ links, submodules, compiled modules and proxies are refused: got , expected holds a link
✗ what is refused leaves nothing behind: got , expected colors shades 
✗ a repository of another protocol is refused: got , expected is no repository
✗ test_rules.wax compiled and ran
✗ test_samples.sh exited 1
✗ test_theory.wax compiled and ran
✗ test_theory_arithmetic.wax compiled and ran
✗ test_theory_connectives.wax compiled and ran
✗ test_theory_connectives_wanted.wax compiled and ran
✗ test_theory_effects.wax compiled and ran
✗ test_theory_effects_wanted.wax compiled and ran
✗ test_theory_elaborate.wax compiled and ran
✗ test_theory_elaborate_wanted.wax compiled and ran
✗ test_theory_excluded_middle_wanted.wax compiled and ran
✗ test_theory_induction.wax compiled and ran
✗ test_theory_logic.wax compiled and ran
✗ test_theory_measures.wax compiled and ran
✗ test_theory_measures_wanted.wax compiled and ran
✗ test_theory_nested.wax compiled and ran
✗ test_theory_overloads.wax compiled and ran
✗ test_theory_prelude_checked.wax compiled and ran
✗ test_theory_prelude_checked_wanted.wax compiled and ran
✗ test_theory_prelude_numbers.wax compiled and ran
✗ test_theory_proof_steps.wax compiled and ran
✗ test_theory_recursors_wanted.wax compiled and ran
✗ test_theory_statements.wax compiled and ran
✗ test_theory_statements_wanted.wax compiled and ran
✗ test_theory_subtypes.wax compiled and ran
✗ test_theory_subtypes_wanted.wax compiled and ran
✗ test_theory_untyped.wax compiled and ran
✗ test_theory_values.wax compiled and ran
✗ test_theory_verify_wanted.wax compiled and ran
✗ test_usage.sh exited 1

## NEWLY PASSING (first 20)
✗ ! Pure on an untyped function nothing calls is checked at each type its body takes
✗ # sets a character safely
✗ & between two functions composes them in reading order
✗ (f|g)(x) is g(f(x))
✗ 0.3̅ * 3
✗ ?. reads the property of a value that is there
✗ And.intro takes both proofs
✗ Even and Odd name each other: one block, each recursor taking both motives
✗ Exists eliminates into Prop only: its witness stays inside proofs
✗ Exists.intro is another name of Exists.witness
✗ False has no proof
✗ To square_english a number: return it times it
✗ True has its proof
✗ [[1, 2], [3, [1, 5]]] find [1, x]
✗ a binder a∈ℕ is a: nat
✗ a block parameter's condition reads the list before it
✗ a block's names are lets
✗ a bool implies itself by the function giving its proof
✗ a bool relation's quotient is the one its joined proposition makes
✗ a break outside a loop leaves nothing

## NOT RUN
none
