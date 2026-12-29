INCOMPLETE: enums maps (no test of those areas exists: test/test_<area>.wax, test/wax/test_<area>.{wax,sh} are all absent; the runner refuses the whole call "no test of enums", so the other 17 areas were run in a second call)

# Landing suite: land-cloud-eleventh-theory

## Setup warnings
none

- Branch: land-cloud-eleventh-theory ab673c9 "test: the provers' tidied names, the theory's other areas"; first parent 89d79b1; main 6b051aa
- Areas: from the commit's cloud-areas line (areas run, not the whole suite)
- Areas asked: check dynamic effects enums functions functions_calls map_helpers maps optional_page return_page rules theory theory_effects theory_induction theory_measures theory_nested theory_overloads theory_statements theory_values 
- Areas run: all asked except enums, maps (46 test files)
- Baseline: 7538b47, 60 seconds old at fetch (full suite: 6583 ✓, 287 ✗ in 502 tests)
- This run: wax tests: 1220 ✓, 136 ✗, 0 skipped in 46 tests, 2873 s
- NEWLY FAILING: none (136 red lines, all with a same-named red line in the baseline)
- NEW lines (test file absent from baseline): none found
- NEWLY PASSING: 5 (a function that gives nothing is no map's, at the user's line; a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other; two proofs of one proposition are equal)
- Run noted "fixed, green now": wax/test_theory.wax: the axioms a law rests on; wax/test_theory_verify.wax: a proposition implies itself by the function giving its proof
- Native wax built: hello green with the tree's compiler (no build errors reported)
- Compiler packed: yes (wax1-5b6098b05c4e7fb4, 7.8M)
- Setup: 34 s; run: ~48 min
