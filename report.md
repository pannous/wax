# Cloud landing suite: land-cloud-tool-read-4

## Setup warnings
none

Branch: land-cloud-tool-read-4, afdac1a3, subject: test: the cloud's run of tool-read-4
First parent: unknown (parent could not be fetched; git rev-parse HEAD^1 failed). main: b51367d3
Areas asked: tool_proof language_proof laws_proof checker_proof
Areas run: tool_proof language_proof laws_proof checker_proof (cloud-areas line, not whole suite)
Baseline: ae2a9c8a (4 hours old), wax tests: 6715 ✓, 275 ✗, 23 ⊘ skipped in 504 tests, 1
This run: wax tests: 11 ✓, 56 ✗, 0 ⊘ skipped in 4 tests, 2871 s; failed: wax/test_checker_proo
NEWLY FAILING vs baseline: none comparable. The baseline holds no result for these four test files, so all red lines are NEW.
NEW red lines by file:
  test_checker_proof.sh.txt 24 red 2 green
  test_language_proof.sh.txt 25 red 8 green
  test_laws_proof.sh.txt 3 red 0 green
  test_tool_proof.sh.txt 4 red 1 green
Newly passing: 0
Typical red lines: Lean says "unknown module prefix 'terms_forms'" (checker_proof); axiom checks print empty or axiom lists (e.g. 'rests on Classical.choice, Quot.sound, propext') instead of expected.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (8.2M). Setup: 50 s. Run: ~48 min (2871 s).
Samples: not asked.
