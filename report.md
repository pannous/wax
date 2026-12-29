# Cloud landing suite: land-cloud-refused-function-unsaid

## Setup warnings
none

Areas: cloud-areas line (46 areas). Areas asked: certificates check check_wanted checker_proof decidability direct_run_proof_steps hello law_runs laws_page laws_wanted samples subtype_laws theory theory_arithmetic theory_connectives theory_connectives_wanted theory_effects theory_effects_wanted theory_elaborate theory_elaborate_wanted theory_excluded_middle_wanted theory_induction theory_logic theory_measures theory_measures_wanted theory_nested theory_overloads theory_prelude_checked theory_prelude_checked_wanted theory_prelude_numbers theory_proof_steps theory_recursors_wanted theory_statements theory_statements_wanted theory_subtypes theory_subtypes_wanted theory_untyped theory_values theory_verify theory_verify_wanted verify_part_1 verify_part_2 verify_part_3 verify_part_4 verify_part_5 verify_part_6 
Areas run: all 46 (no NOT RUN, no INCOMPLETE; samples folder present)
Branch: land-cloud-refused-function-unsaid 89e7ad0 'test: refused-function-unsaid and the programs with proofs, never to land'; first parent 0741a8b; main 6b051aa
Baseline: 4fad639 (26 minutes old at the check): wax tests: 6597 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 1
This run: wax tests: 989 ✓, 127 ✗, 3 ⊘ skipped in 46 tests, 1276
Native wax built: yes (hello green in 10 s); compiler packed: yes (wax1-5257f122830ccd28, 7.8M). Setup: ~7 min. Run: ~213 min (12767 s).

## NEWLY FAILING (13 by name; 12 lines below)
✗ a host's operation giving a type that may be a proposition proves nothing: got "refused by proof\nrefused by proof", expected "refused by proof"
✗ test_certificates.sh exited 137
✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of , last in: /home/user/wax/data/wax-tests/wax1-5257f122830ccd28/bin/wax /home/user/wax/data/wax-tests/wax1-5257f122830ccd28/bin/wax-seed/wax.wasm /home/user/w
✗ verifies lib/exact_reals.wax: got 1 is_opaque: refused by argument type: y is a Term, and list·size(Term) takes a list<Term>, expected 0 
✗ verifies lib/extra/real_field.wax: got 1 is_opaque: refused by argument type: y is a Term, and list·size(Term) takes a list<Term>, expected 0 
✗ verifies lib/laws.wax: got 1 trial: lib/laws.wax line 38:63: refused by argument type: no LawTrial takes (() -> bool, list<text>); the nearest:, expected 0 
✗ verifies lib/math/group.wax: got 1 orderings: refused by argument type: y is a int, and list·size(int) takes a list<int>, expected 0 
✗ verifies lib/reals.wax: got 1 is_opaque: refused by argument type: y is a Term, and list·size(Term) takes a list<Term>, expected 0 
✗ verifies samples/errors/errors.wax: got 1 , expected 0 
✗ verifies samples/graphics/fluid_25d.wax: got 1 , expected 0 
✗ verifies samples/graphics/fluid_flame_mouse.wax: got 1 , expected 0 
✗ verifies samples/laws/kitchensink.wax: got 137 , expected 0 
✗ verifies samples/storage/store.wax: got 1 , expected 0 

NEW (test file absent from baseline): none

## NEWLY PASSING: 165 (baseline-red lines of the areas that now pass), first 20
✗ ! Pure on an untyped function nothing calls is checked at each type its body takes
✗ ! Pure stands in the signature after the result type
✗ # sets a character safely
✗ & between two functions composes them in reading order
✗ (f|g)(x) is g(f(x))
✗ 0.3̅ * 3
✗ False has no proof
✗ To square_english a number: return it times it
✗ True has its proof
✗ [[1, 2], [3, [1, 5]]] find [1, x]
✗ a binder a∈ℕ is a: nat
✗ a block parameter's condition reads the list before it
✗ a bool relation's quotient is the one its joined proposition makes
✗ a built list equals the written one: bracketed
✗ a built list equals the written one: separated
✗ a by in a let proves the statement its name is declared
✗ a by names a law the program does not define
✗ a call's proof may name a letter its arguments' types give
✗ a chain of steps proves its statement, each step by its own law
✗ a check line's steps are done and the page's text compared
