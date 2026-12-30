# Cloud landing suite: land-cloud-tool-read-1

## Setup warnings
none

Branch: land-cloud-tool-read-1, a24b94a6 "test: the cloud's run of tool-read-1"; first parent a4514e1c; main e135642d.
Areas: from the commit (`cloud-areas:`) — Areas asked: checker_proof language_proof tool_proof. Areas run: the same three (plus hello check).
Baseline: e135642d, 3 hours old (6709 ✓, 273 ✗ in 504 tests). It holds none of the three test files, so every red line here is NEW.
This run: wax tests: 31 ✓, 5 ✗, 0 ⊘ skipped in 3 tests, 9486 s
Newly failing (all NEW, none of the files are in the baseline): 
- wax/test_checker_proof.sh: ✗ test_checker_proof.sh exited 137
- wax/test_checker_proof.sh: ✗ test_checker_proof.sh ran to its end: got stopped after 120 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 7200 s, last in: lean -R . -o shipped_code.olean shipped_code.lean
- wax/test_language_proof.sh: ✗ Lean takes every module, no theorem left open: got ./tool_read.said:tool_read.lean:2:0: error: unknown module prefix 'shipped_parts', expected ...
- wax/test_language_proof.sh: ✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap: got program_compiles rests on Classical.choice, Quot.sound, propext
- wax/test_tool_proof.sh: ✗ test_tool_proof.sh ran to its end: got stopped (guarded.sh killed the tree at 9.1 GB, past the 9 GB cap; largest lean 5.8 GB on terms_forms.lean)
NEW lines by file: checker_proof 2, language_proof 2, tool_proof 1.
Newly passing: 0.
Native wax built: yes (hello 13 ✓). Compiler packed: yes (8.0M). Setup: 33 s. Run: ~158 min.
