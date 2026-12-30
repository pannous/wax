INCOMPLETE: broadcasting exact_reals decimals (no test file of those names exists; run.sh says "no test of …")

# Landing suite: land-cloud-thirtysecond-roots

## Setup warnings
none (the toolchain output had no WARNING line; the line "samples/graphics/ez_trees: fetching …" is a fetch note)

- Branch: land-cloud-thirtysecond-roots 422a8cc8 "test: verify-roots and unsigned-shift together"; first parent 530501cd; main 0ead9dab
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: modules broadcasting rules functions_calls functions roots reals hyperreal exact_reals math wgsl numbers samples theory theory_verify direct_run_proof_steps language_proof checker_proof units decimals
- Areas run (two runs, as run.sh refuses a name without tests): rules functions_calls roots reals hyperreal math wgsl numbers samples language_proof checker_proof units; then modules functions theory theory_verify direct_run_proof_steps. (theory/functions matched all test_theory_*/test_functions_* files.) Not run: broadcasting, exact_reals, decimals (no such tests).
- Baseline: 8e783c6b (4 minutes ago) full suite: 6697 ✓, 284 ✗, 23 ⊘ in 504 tests
- Run 1: wax tests: 462 ✓, 0 ✗, 3 ⊘ skipped in 15 tests, 5018 s
- Run 2: wax tests: 1006 ✓, 114 ✗, 0 ⊘ skipped in 37 tests, 1542 s (failures: test_functions_wanted, wax/test_modules, wax/test_theory*, all also red in the baseline)
- NEWLY FAILING (by test name vs baseline): none. Note run 2's own "regressions, red and not in test/reds.txt": wax/test_theory_arithmetic.wax: a bound no hypothesis gives is not Proved (also red in the baseline).
- NEW lines (files absent from baseline): none
- NEWLY PASSING: 0
- Native wax built: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes (wax1-b2514202ada5b282, 7.7M)
- Setup: 29 s; runs: ~85 min + ~26 min
