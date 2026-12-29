# Cloud landing suite: land-cloud-unused-hint

## Setup warnings
none

- Branch: land-cloud-unused-hint e3500d17 "test: the hint of unused values from the extension"; first parent 2be4278f; main d6b0483b
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: hello effects samples binding dynamic signals variable_page as_page reader operators rules cli functions functions_calls lists
- Areas run: the same 15 (30 tests); all result files hold ✓/✗ lines; NOT RUN: none; samples present
- Baseline: 4fad6394 (4 minutes old at fetch), wax tests: 6597 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 1
- This run: wax tests: 1032 ✓, 25 ✗, 3 ⊘ skipped in 30 tests, 2488 s; failed: test_effects_wanted.wax test_functions_wanted.wax wax/test_effects.wax wax/test_effects_refusals_wanted.wax wax/test_operators_w
- NEWLY FAILING: none
- NEW (test file not in baseline): none
- NEWLY PASSING: 0
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-71dc25c3a501fafb, 7.8M)
- Setup: about 6 min (toolchain + hello); run: 2488 s (~41 min)
- 25 reds in the run, all also red in baseline (the *_wanted and theory files).
