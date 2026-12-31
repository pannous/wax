# Cloud landing suite: land-cloud-tool-read-8

## Setup warnings
none

- Branch: land-cloud-tool-read-8, c914d096, "test: the cloud's run of tool-read-8"; first parent 38f64036; main bfd90095
- Areas: from the commit (cloud-areas line)
- Areas asked: language_proof laws_proof tool_proof
- Areas run: language_proof laws_proof tool_proof (all three have result files)
- Baseline: f9d75711 (14 minutes old) full suite: 6771 ✓, 273 ✗ in 504 tests. It holds no line for these three files.
- This run: wax tests: 36 ✓, 1 ✗, 0 ⊘ skipped in 3 tests, 4611 s; failed: wax/test_tool_proof.sh
- NEWLY FAILING / NEW (baseline has no test_tool_proof): `✗ test_tool_proof.sh ran to its end: got stopped`
  - cause: guarded.sh killed a runaway at the 1800 s CPU cap: `lean -R . -o shipped_code.olean shipped_code.lean`
  - also listed by the run as a regression, red and not in test/reds.txt
- Newly passing: 0
- Native wax built: hello green with the tree's compiler (built); no build errors noted
- Compiler packed: yes, wax1-5b76599cdffcb270, 8.3M
- Setup: ~46 s. Run: ~77 minutes.
