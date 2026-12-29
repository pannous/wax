# Cloud landing suite: land-cloud-names-one-value

## Setup warnings
none

- Branch: land-cloud-names-one-value, eddc50a1, "test: the stack with a function's name as one value and its proof"; first parent ef5cd274; main bad3e8ee
- Areas: from the commit's `cloud-areas:` line: hello language_proof checker_proof functions. Areas asked = areas run.
- Baseline: ee3091e0 (10 minutes old) 6444 ✓, 289 ✗ in 501 tests
- This run: 321 ✓, 9 ✗, 0 ⊘ in 9 tests, 4839 s (ran about 80 minutes)
- Native wax built; compiler packed (wax1-0adda92fa21dd435, 7.8M). Setup about 32 s.

## NEWLY FAILING (6; none of them is in main's baseline reds)
- ✗ Lean takes every module, no theorem left open (language_proof): `beginning.lean:25:8: error: (kernel) declaration type mismatch, 'Language.Wasm.leaves_some' has type ...`; beginning.lean:41 and :54 application type mismatch
- ✗ the kernel's emitted module, once loaded and started, has the store those calls begin with (language_proof): same kernel mismatch at beginning.lean:25:8
- ✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host... (language_proof): `program is not checked: one before it failed`
- ✗ Lean takes every module about the checker, no theorem left open (checker_proof): `checker_in_wasm.lean:2:0: error: import followed failed, environment already contains 'Language.Kernel.onward' from maps`
- ✗ a finished call of the checker's emitted functions lets in only what the rules license... (checker_proof): got `program_compiles rests on ...` and `runtime_compiles rests on ...`, expected the program_compiles line only
- ✗ wax/test_functions.wax: a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]

NEW lines (in a test file the baseline lacks): none listed apart.
Newly passing: not meaningful for an areas run (only compared files that ran; test_functions_wanted reds unchanged).
