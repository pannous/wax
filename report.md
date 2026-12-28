# Cloud landing suite: land-cloud-proofs-on-stack-2

## Setup warnings
none

- Branch: land-cloud-proofs-on-stack-2, f237629, "test: the proofs over the after-tag stack"; first parent 7f7463c; main 336ac72 (at checkout time)
- Areas: from the commit's `cloud-areas:` line (not the whole suite): hello language_proof checker_proof. Areas asked = areas run (all three produced result files).
- Baseline: 7293cbc (3 minutes old at run end), main's full suite: "6429 ✓, 288 ✗ in 501 tests"; the baseline holds no red line for test_language_proof or test_checker_proof.
- This run: 42 ✓, 4 ✗, 0 skipped in 3 tests, 4286 s (~71 min). The run was finished (summary line present).

## NEWLY FAILING (4)
- ✗ test_checker_proof.sh ran to its end: got stopped  (guarded.sh killed a runaway at 9.0 GB, cap 9 GB: `lean -R . -o program_read.olean program_read.lean` at 7.0 GB; the sandbox is memory-limited, so this may be the environment, not the branch; the test was restarted once and still ended stopped)
- ✗ print and what it does with the memory it shares with the host are compiled to what their forms mean: got , expected   bytes_placed(text) → int
- ✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got , expected   hashed(text, int) → int
- ✗ the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean: got , expected   trimmed(list<int>) → Magnitude

NEW lines (test file absent from baseline): none. Newly passing: not meaningful for an areas run (baseline has no red line of these files).

- Native wax built: yes (hello green, 13 ✓ in 9 s). Compiler packed: yes, wax1-a4d534df43fc4d88 (7.7M).
- Setup: ~50 s. Run: ~71 min.
