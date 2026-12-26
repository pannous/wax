# Cloud landing suite: land-cloud-value-in-a-type-2

## Setup warnings
none

Branch: land-cloud-value-in-a-type-2 41dc5a2 — test: a value in a type, typed before it is read
First parent: c4a75a3; main: 9a183bf (fetched later: results baseline commit c318393, 7 minutes old)
Areas asked: (none) — whole suite. Areas run: whole suite (488 tests).
Baseline (c318393): wax tests: 6098 ✓, 327 ✗, 20 ⊘ skipped in 488 tests, 8811 s
This run: wax tests: 6077 ✓, 331 ✗, 20 ⊘ skipped in 488 tests, 1

## NEWLY FAILING (4)
- ✗ a law states equality of lists of a subtype, the list type as it is written: got "…list_of_subtype.wax line 2:76: (Call made 2) is read as the value's term where typing reads it, not at its declaration: law made_same: Equal(list<nat>, made(2), made(2)) := Equal…
- ✗ rebuilt(): got wasm trap: interrupt, expected it runs
- ✗ test_language_proof.sh exited 137
- ✗ test_language_proof.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway … last in: lean -R . -o beginning.olean beginning.lean
(the last three are one timeout of test_language_proof.sh, likely slow cloud lean; the first looks branch-related)

NEW lines: 0. NEWLY PASSING: 0. NOT RUN: none.
Native wax built: yes (hello green). Compiler packed: yes (wax1-94353ffe78b8e875). Setup 46 s. Run 203 min.
