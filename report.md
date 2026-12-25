# Landing suite: land-cloud-subtype-add2

## Setup warnings
none

- Branch: land-cloud-subtype-add2 c99cc0a "test: areas of subtype-add2"; first parent 938578a; main 3d5f22e
- Areas asked: array conversion direct_run_proof_steps dynamic effects for_wanted functions_calls generic_fields hello lambda_page lists map_helpers maps_page rules samples self subtype subtype_lists_wanted subtype_page types 
- Areas run: the same (34 tests ran; every asked area produced a result file; samples ran green, 43 samples present)
- Baseline: a41dbfa (32 minutes old) "5781 ✓, 394 ✗, 20 ⊘ skipped in 484 tests"
- This run: 945 ✓, 35 ✗, 4 ⊘ skipped in 34 tests, 1966 s
- Failed files: test_conversion_wanted, test_dynamic_wanted, test_effects_wanted, test_for_wanted, test_subtype_lists_wanted, test_subtype_wanted, wax/test_effects, wax/test_effects_refusals_wanted, wax/test_subtype_wanted

## NEWLY FAILING
none (all 35 red names are red in main's baseline)

## NEW (file not in baseline)
none

## NEWLY PASSING
3 (by name): a filtered list of a subtype is a list of ints where one is wanted; a filtered list of a subtype written as a list of ints is a copy; an int added to a list of a subtype is checked and added
(The run also lists 6 subtype_lists_wanted tests as "fixed, green now".)

- Native wax built: yes (hello green, 13 ✓ in 8 s)
- Compiler packed: yes (wax1-05a8af4132fac91e, 4.8M)
- Setup: 37 s; run: ~33 min
