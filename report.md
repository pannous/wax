# Cloud landing suite: land-cloud-simplify-ranges-2

## Setup warnings
none

- Branch: land-cloud-simplify-ranges-2, 38c0f42 "fix: a list with a missing item gives nothing, where the missing one was left out"; first parent 3e2e88e; main f6930a2
- Areas: from the commit (`cloud-areas:` line, 42 areas). Areas asked: all 42; areas run: all 42 (61 test files, none NOT RUN, samples ran).
- Baseline: main's test/results.txt, 44ee516, 71 minutes old (full suite): `6417 ✓, 300 ✗, 23 ⊘ in 501 tests`
- This run: `wax tests: 1603 ✓, 139 ✗, 6 ⊘ skipped in 61 tests, 8189 s`

## NEWLY FAILING (2 lines, one test)
- ✗ test_language_proof.sh exited 137
- ✗ test_language_proof.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: lean -R . -o beginning.olean beginning.lean
  (A timeout of the lean proof run on the slow cloud box; not a wrong value. The baseline's run of it did not time out.)

All other 137 red lines are also red on main's baseline (effects, theory_*, cli_wanted, native, ...).
NEW lines (files the baseline lacks): none.
NEWLY PASSING: 3 by name (approximate: baseline-red names that pass here): "a position proved in range from the loop's bounds leaves no check", "a universe never holds itself", "levels do not include each other".

- Native wax built: yes (hello green, 13 ✓ in 13 s)
- Compiler packed: yes (wax1-d4a3deb8c532f708, 5.8M)
- Setup: 43 s toolchain; run: about 137 minutes wall
