# Cloud landing run: land-cloud-tool-read-9

## Setup warnings
none

UNFINISHED-CHECK: the run printed its summary, but its only test timed out (see below).

- Branch: land-cloud-tool-read-9, 0b8c2c76, "test: the cloud's run of tool-read-9"
- First parent: dba34301; origin/main: f9d75711
- Areas: from commit line `cloud-areas: tool_proof`
- Areas asked: tool_proof; Areas run: tool_proof (test/wax/test_tool_proof.sh)
- Baseline: dd002240 (38 minutes old, full suite) — it holds no line for test_tool_proof, so these are NEW lines
- Summary: wax tests: 0 ✓, 2 ✗, 0 ⊘ skipped in 1 tests, 7202 s  (baseline: 6819 ✓, 272 ✗, 23 ⊘ in 505 tests)

## Newly failing / NEW lines (wax/test_tool_proof.sh, 2 lines, both NEW)
- ✗ test_tool_proof.sh exited 137
- ✗ test_tool_proof.sh ran to its end: got stopped after 120 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 7200 s, last in: lean -R . -o shipped_code.olean shipped_code.lean

The lean check of shipped_code.lean never finished: it ran ~42+ CPU minutes; I stopped the first lean process (past the 1800 s cap), the test restarted it, and the whole-test cap of 7200 s killed it. No test-level pass or fail of the proofs was reached.

- Newly passing: 0
- Native wax built: yes (tree compiler built, hello green 13 ✓)
- Compiler packed: yes (wax1-5b76599cdffcb270, 8.4M)
- Run: 120 minutes; setup+hello ~ 9 minutes
- Claim note: land-cloud-tool-read-10 (newest) was already claimed by another run, so this run took tool-read-9.
