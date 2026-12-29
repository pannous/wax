# Cloud landing suite: land-cloud-proofs-on-stack-7

## Setup warnings
none

- Branch: land-cloud-proofs-on-stack-7, 2ce746d, "trial: the stack and the Lean lines, without a function's name as one value"
- First parent: 2a82ca4; main: bad3e8e
- Areas: cloud-areas line, only those run. Areas asked: hello checker_proof functions language_proof. Areas run: the same four (9 test files).
- Baseline: bad3e8e, 3 hours old (hourly full-suite results). Baseline summary: wax tests: 6438 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, 11197 s; fa
- Run summary: wax tests: 321 ✓, 6 ✗, 0 ⊘ skipped in 9 tests, 4655 s; failed: test_functi (4655 s, ~78 min; setup 45 s)
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-d73ecdfc67642bb3, 7.8M)
- Note: checker_proof and language_proof share a Lean turn lock, so the run was slow.

## NEWLY FAILING (3)
- ✗ Lean takes every module about the checker, no theorem left open
- ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
- ✗ a function that gives nothing is no map's, at the user's line
Full lines:
✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:2:0: error: import followed failed, environment already contains 'Language.Kernel.onward' from maps, expected 
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]

## NEW lines (test file not in baseline): none
## Newly passing: 0
Other red lines (3, test_functions_wanted: square_english / add_to) are red in the baseline too.
