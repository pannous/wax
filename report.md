INCOMPLETE: tool_proof ran but did not finish (killed by the memory cap); no verdict on its content

# Cloud landing run: land-cloud-tool-read-19

## Setup warnings
none

- Branch: land-cloud-tool-read-19, 5765fb24, "test: the cloud's run of tool-read-19"; first parent ba9d2c5c; origin/main eb9e9ac0
- Areas: from the commit (`cloud-areas: tool_proof`). Areas asked: tool_proof. Areas run: tool_proof (wax/test_tool_proof.sh).
- Baseline: 1ed4849b (3 hours old) "wax full suite 6855 ✓, 275 ✗ in 508 tests" — it holds no line for test_tool_proof, so nothing to compare.
- Summary: `wax tests: 0 ✓, 1 ✗, 0 ⊘ skipped in 1 tests, 5469 s; failed: wax/test_tool_proof.sh`
- Cause: `guarded.sh: killed a runaway: it took 9.1 GB, past the cap of 9 GB ... largest 5.7 GB: lean -R . -o shipped_part_0.olean shipped_part_0.lean`. Before that, an earlier `lean ... shipped_code.lean` ran ~20 min and `shipped_part_0.lean` hit the 1800 s cap. Result line: `✗ test_tool_proof.sh ran to its end: got stopped`. Likely a sandbox resource limit (memory/time on Lean) rather than a wax regression; not confirmed.
- Newly failing: only the above (infrastructure stop, not a assertion). Newly passing: 0.
- NEW lines by file: wax/test_tool_proof.sh: 1 (the stop line)
- Native wax built: hello green (13 ✓), installed/tree wax used.
- Compiler packed: yes, wax1-ac840c29fd1c8905 (8.5M, build.tar.xz).
- Setup: 36 s. Run: ~91 min.
