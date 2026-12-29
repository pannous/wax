# Cloud landing suite: land-cloud-verify-programs-3

## Setup warnings
none

- Branch: land-cloud-verify-programs-3, c3d82e7, "test: a share of the programs with proofs is verified, never to land"
- First parent: 1b9e34f; main: ee3091e
- Areas asked: verify_part_5 verify_part_6 (cloud-areas line in the commit)
- Areas run: verify_part_5 verify_part_6 (both have result files); NOT RUN: none
- Baseline: ee3091e, 3 hours old, "chore: wax full suite". Its summary: wax tests: 6444 ✓, 289 ✗, 23 ⊘ in 501 tests
- This run: wax tests: 58 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 1947 s
- Newly failing: none by name. The baseline holds neither verify_part_5 nor verify_part_6, so both red lines are NEW (2 in wax/test_verify_part_5.sh, 0 in verify_part_6):
  - ✗ verifies samples/graphics/paint_function.wax: got 1 .../lib/host/native/gpu.wax line 569:9: this calls member_laid_out (line 589 of gpu.wax), which wax refuses: why = member_laid_out(layout, name, values[name])
  - ✗ verifies lib/laws.wax: got 1 trial: lib/laws.wax line 38:63: refused by argument type: no LawTrial takes (() -> bool, list<text>); the nearest:, expected 0
- Newly passing: 0 (the baseline has no lines for these files). The run's own summary lists them as regressions: red and not in test/reds.txt.
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-8bd49adf9558210c, 7.3M).
- Setup: 56 s. Run: about 33 minutes (1947 s); job-slot waited 600 s on slots held by verify.wasm runs.
