INCOMPLETE: native (the runner skipped it: nothing under its paths changed since origin/main)

# Cloud landing suite: land-cloud-matrix-words

## Setup warnings
none

- Branch: land-cloud-matrix-words f8fc1af "chore: cloud run of matrix-words on main"; first parent be5d463; main ee3091e
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: matrix samples numeric sound music image draw storage tables shaders graphics_wanted array_wanted list lists standard_library library random modules use_page guardrails native
- Areas run: all of those except native
- Baseline: ee3091e, 2 hours old, "wax tests: 6444 ✓, 289 ✗, 23 ⊘ in 501 tests"
- This run: wax tests: 697 ✓, 9 ✗, 8 ⊘ skipped in 31 tests, 2599 s; failed: test_graphics_wanted.wax wax/test_guardrails.wax w
- NEWLY FAILING: none
- NEW lines (test file absent from baseline): none
- Newly passing: count 278 is an artefact (baseline holds reds of tests not run here); not meaningful.
- Red lines (all also red in the baseline): graphics card field read-back (got 0, expected 1); guardrails one-fit, emit-infers-type, long-file, same-shape, one-owner, in-tree, copied-growth; modules "a compiled module and the program using it share the values of a file both use" (got "0", expected "2"). The runner flags guardrails emit-infers-type as red and not in test/reds.txt.
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (7.2M).
- Setup: 38 s. Run: about 43 min (2599 s).
