# Cloud landing suite: land-cloud-names-one-value-2

## Setup warnings
none

- Branch: land-cloud-names-one-value-2 c148edd: test: a function name as one value, with its proof and the loading proof
- First parent: 8d4c7ba; main: ee3091e
- Areas: from the commit's cloud-areas line. Areas asked: hello language_proof checker_proof functions. Areas run: hello language_proof checker_proof functions (all ran, 9 test files incl. functions parts)
- Baseline: ee3091e, 2 hours old: 6444 ✓, 289 ✗ (whole suite)
- This run: wax tests: 321 ✓, 9 ✗, 0 ⊘ skipped in 9 tests, 5094 s

## NEWLY FAILING (6, not red in baseline)
✗ Lean takes every module about the checker, no theorem left open
✗ Lean takes every module, no theorem left open
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
✗ a function that gives nothing is no map's, at the user's line
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with

Details:
✗ To square_english a number: return it times it: got line 22:4: nothing defines square_english, neither the program nor the library: To square_english a number: return it times it, expected it compiles
✗ after to a definition head needs no parentheses: got line 18:72: no add_to takes (int, int); the nearest:, expected it compiles
✗ an English To definition, as to defines: got line 23:50: nothing defines square_english, neither as a function nor as a field of int: check("an English To definition, as to defines", square_english 3, 9), expected it compiles
✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:27:39: error: Tactic `decide` proved that the proposition, expected 
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]
✗ Lean takes every module, no theorem left open: got ./beginning.said:beginning.lean:59:8: error: (kernel) application type mismatch, expected 
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got program_loaded rests on Classical.choice, Quot.sound, propext
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext

Red in baseline too: the 3 test_functions_wanted lines.
NEW lines (file not in baseline): none identified; newly passing: 0 checked
- Native wax built: yes (hello green, 8 s); compiler packed: yes (wax1-0adda92fa21dd435, 7.8M)
- Setup 35 s; run about 85 min (5094 s)
