# Cloud landing suite: land-cloud-tool-read-16

## Setup warnings
none

Branch: land-cloud-tool-read-16, 3d44c95f, 'test: the cloud's run of tool-read-16'; first parent 1e12ca60; main 7c0b2b66
(the webhook named land-cloud-tool-read-15; the newest unclaimed branch was -16, claimed instead)
Areas: cloud-areas line present: language_proof laws_proof
Areas asked: language_proof laws_proof
Areas run: language_proof laws_proof (wax/test_language_proof.sh, wax/test_laws_proof.sh)
Baseline: 1ed4849b, 44 minutes old; its summary: wax tests: 6855 ✓, 275 ✗, 23 skipped in 508 tests
Summary: wax tests: 2 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 454 s

NEWLY FAILING: none by name vs baseline (baseline holds neither file).
NEW (files absent from baseline), both red (not in test/reds.txt):
- ✗ the forms of factorial are exported: got /home/user/wax/wax/prove/forms_exported.wax line 217:43: this calls form_lean (line 149 of forms_exported.wax), which wax refuses: ".prim ${quoted(operation)} ${bracketed([form_lean(held)] + sorts.compact().flat …
- ✗ the forms of laws are exported: got /home/user/wax/wax/prove/forms_exported.wax line 217:43: this calls form_lean (line 149 of forms_exported.wax), which wax refuses: ".prim ${quoted(operation)} ${bracketed([form_lean(held)] + sorts.compact().flat …
NEW count by file: wax/test_language_proof.sh 1, wax/test_laws_proof.sh 1
Newly passing: 0
Native wax built: yes (hello green, 13 ✓); compiler packed: yes (8.5M)
Setup 34 s; run 454 s (7.6 min)
