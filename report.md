# Cloud landing run: land-cloud-tool-read-22

## Setup warnings
none

Branch: land-cloud-tool-read-22, 9b3d83fe, "test: the cloud's run of tool-read-22". First parent: 6b81bcaa. main: 99f347cc (fetched after the run, so it may differ from the checkout's; the clone could not resolve it at the start).
Note: the trigger named land-cloud-tool-read-21; per the instructions the newest unclaimed branch, land-cloud-tool-read-22, was taken.
Areas: cloud-areas line present. Areas asked: tool_proof. Areas run: tool_proof (wax/test_tool_proof.sh).
Baseline: 1ed4849b, 3 hours old; 6855 ✓, 275 ✗ in 508 tests. The baseline holds no tool_proof file, so every red line of it is NEW.
This run: wax tests: 0 ✓, 1 ✗, 0 skipped in 1 tests, 451 s (hello green: 13 ✓).
Newly failing: none comparable (no baseline for this test).
NEW (test file absent from baseline): wax/test_tool_proof.sh: 1 line:
✗ the forms of ../../prove/verify are exported: got /home/user/wax/wax/prove/laws.wax line 135:2: this calls terms_made (line 56 of bodies.wax), which wax refuses: terms_made()
Newly passing: 0.
Native wax built: hello passed with the tree's compiler; no build errors seen. Compiler packed: yes (wax1-effc936cdbeb41e6, 8.5M).
Run: about 8 min.
