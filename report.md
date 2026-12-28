# Cloud landing suite: land-cloud-parts-in-modules-3

## Setup warnings
none

Branch: land-cloud-parts-in-modules-3 @ 253d665 "test: the programs read whole, their terms apart"; first parent 17d9eeb; origin/main 336ac72.
Areas: from the commit's `cloud-areas:` line (not the whole suite). Areas asked: hello language_proof checker_proof. Areas run: hello language_proof checker_proof (all three have result files).
Baseline: main's test/results.txt, d15daec, 4 hours old (full suite: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests).
This run: wax tests: 42 ✓, 4 ✗, 0 ⊘ skipped in 3 tests, 3111 s (hello 13 ✓ in 7 s).

## NEWLY FAILING (4; none of them red in the baseline)
- ✗ test_checker_proof.sh ran to its end: got stopped
- ✗ print and what it does with the memory it shares with the host are compiled to what their forms mean: got , expected   bytes_placed(text) → int
- ✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got , expected   hashed(text, int) → int
- ✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean: got , expected   trimmed(list<int>) → Magnitude

Caveat: guarded.sh killed a runaway during the run: "it took 9.0 GB, past the cap of 9 GB ... the largest, 7.0 GB: lean -R . -o program_read.olean program_read.lean". The checker_proof "stopped" matches that kill. The three language_proof lines have empty "got" text. They may be memory-cap casualties of this sandbox rather than real regressions. I did not rerun them to tell.

NEW lines (test file absent from baseline): none. NEWLY PASSING: 0.
Native wax built: yes (hello green). Compiler packed: yes (wax1-3688d6cfcd032ee1, 7.6M). Setup: 46 s toolchain plus 7 s hello. Run: about 52 minutes.
Note: another run had claimed land-cloud-proofs-on-stack-2 at the same moment, so this run took the next branch, parts-in-modules-3.
