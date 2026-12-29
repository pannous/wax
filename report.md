# Landing suite: land-cloud-prover-fixes

## Setup warnings
none

- Branch: land-cloud-prover-fixes, 5de23e2 "test: the whole suite on both prover fixes, measure-stops-early and verdict-by-order"; first parent 8b45a0d; main 00c6397
- Areas: whole suite (no cloud-areas line). Areas asked: none. Areas run: all. SAMPLES ran (samples folder present).
- Baseline: bad3e8e (3 hours ago), "wax tests: 6438 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, 11197 s"
- This run: wax tests: 6446 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 10950 s
- NEWLY FAILING (1), test_guardrails.wax:
  `✗ emit-infers-type` — wax/core/emit/emitter.wax:328 `left = leaves() + instruction(BRANCH_IF, [jump(form, f, Exit)])`; "emit-infers-type: wax/core/emit/emitter.wax has 1, 0 allowed"
- NEW lines (test file not in baseline): none
- NEWLY PASSING: 0
- NOT RUN: none
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-433b50c6a9a90512, 7.2M).
- Setup: 42 s; run: ~183 min (10950 s)
