# Cloud landing suite: land-cloud-check-refusal-fails-3

## Setup warnings
none

- Branch: land-cloud-check-refusal-fails-3, bcb3765e, "test: wax verify fails where the check refuses a definition, on main with law-run-ends"
- First parent: b2691fd6; main: see fetch (origin/main moved on after the baseline commit 9917167b)
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: hello library native. Areas run: hello library native (all three have result files).
- Baseline: 9917167b, 21 minutes old, full suite: 6761 ✓, 274 ✗, 23 ⊘ in 504 tests
- This run: wax tests: 416 ✓, 0 ✗, 3 ⊘ skipped in 4 tests, 1242 s
- NEWLY FAILING: none. NEW lines: none. NEWLY PASSING: none (the baseline's red lines are outside these areas).
- NOT RUN: none. Skips (environment): no static libwarp_wasmtime.a; root reads every file; no SDL3.
- Note: run.txt shows two "Killed" guarded lines (the guard ended a slow process); no test is red.
- Native wax built: yes (hello green). Compiler packed: yes (wax1-6315d974dcfe53ae, 8.0M). Setup: 43 s. Run: ~21 min.
