# Cloud landing suite: land-cloud-tool-alone

## Setup warnings
none

UNFINISHED-free run, but RED: test_tool_proof.sh was killed by guarded.sh (a Lean compile ran past the CPU cap).

- Branch: land-cloud-tool-alone, 49fdffdd, "test: the cloud's run of tool-alone"
- First parent: dfa9a8a5 (deepen failed: "Needed a single revision"; parent read from the clone). main: 4323cfed
- Areas (from cloud-areas line): tool_proof. Areas asked: tool_proof. Areas run: tool_proof (hello also green: 13 ✓, 0 ✗).
- Baseline: 941208e8, 14 minutes old (full suite, 6761 ✓, 274 ✗). It holds no tool_proof lines at all.
- Summary: `wax tests: 0 ✓, 2 ✗, 0 ⊘ skipped in 1 tests, 3289 s; failed: wax/test_tool_proof.sh`
- Newly failing: none by baseline comparison; both lines are NEW (file absent from baseline):
  - ✗ test_tool_proof.sh exited 137
  - ✗ test_tool_proof.sh ran to its end: got stopped after 54 minutes, guarded.sh: killed a runaway: it ran a process's CPU time past the cap of 1800 s: lean -R . -o shipped_code.olean shipped_code.lean
- NEW lines: 2 in wax/test_tool_proof.sh
- Newly passing: 0
- Native wax built: yes (hello green). Compiler packed: yes (wax1-6c9891a6546c4024, 8.2M).
- Setup: 39 s. Run: about 55 minutes.
