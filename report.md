# Cloud landing suite: land-cloud-tool-read-15

## Setup warnings
none

- Branch: land-cloud-tool-read-15, 54904d66, "test: the cloud's run of tool-read-15"; first parent 1e12ca60; main 7c0b2b66
- Areas: cloud-areas line present, areas run only. Areas asked: tool_proof . Areas run: tool_proof (wax/test_tool_proof.sh).
- Baseline: 1ed4849b, 37 minutes old: "6855 ✓, 275 ✗ in 508 tests"
- This run: wax tests: 0 ✓, 1 ✗, 0 ⊘ skipped in 1 tests, 272 s
- NEWLY FAILING / NEW: the baseline holds no line of wax/test_tool_proof.sh, so its red line is NEW (1 line in test_tool_proof.sh), not in test/reds.txt:
  ✗ the forms of ../../prove/verify are exported: got wax/prove/forms_exported.wax line 217:43: this calls form_lean (line 149 of forms_exported.wax), which wax refuses ...; line 195:38: this calls sorted_lean (line 213), which wax refuses ...; line 232:1: this calls function_lean (line 232), which wax refuses ...
- Newly passing: 0
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-d04da47031c28bd7, 8.5M)
- Setup: 33 s; run: ~4 min
- Note: first pick land-cloud-library-searched-rebased was already claimed concurrently; this run took the next unclaimed.
