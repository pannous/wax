INCOMPLETE: none missing, but the one asked test went RED (killed by the memory cap, no verdict on the proof itself)

# Landing suite: land-cloud-fifteenth-checker

## Setup warnings
none

- Branch: land-cloud-fifteenth-checker, bab902fb, "test: the checker proof with its large parts alone"
- First parent: not fetchable (`--deepen=1` gave no parent in this clone); main: 4fad6394 (checkout origin/main at fetch time)
- Areas: `cloud-areas: checker_proof` (areas run, not the whole suite)
- Areas asked: checker_proof; Areas run: checker_proof
- Baseline: 4fad6394 19 minutes old, full suite 6597 ✓, 281 ✗ in 502 tests. It holds no checker_proof lines, so the red line is NEW.
- This run: `wax tests: 0 ✓, 1 ✗, 0 ⊘ skipped in 1 tests, 1306 s; failed: wax/test_checker_proof.sh`
- Newly failing (NEW file, not in baseline):
  `✗ test_checker_proof.sh ran to its end: got stopped`
  Cause: `guarded.sh: killed a runaway: it took 9.0 GB, past the cap of 9 GB. The tree took it together, no process past the cap alone (11 processes; the largest, 7.3 GB: lean -R . -o program_part_5.olean program_part_5.lean)`
  So the lean check of program_part_5 needs about 7.3 GB, and with the other parts the tree passed the 9 GB cap in this sandbox.
- Newly passing: 0
- Native wax built: not checked separately; hello was green with the installed wax (13 ✓, 0 ✗, 7 s)
- Compiler packed: yes (wax1-ea3da8c4ee0ef0ea, 7.9M)
- Setup: 65 s; run: about 22 minutes (1306 s)
