# Cloud landing suite: land-cloud-kept-typed-areas

## Setup warnings
none

- Branch: land-cloud-kept-typed-areas @ 6b6564b "chore: cloud run of kept-typed-values on main"; first parent 7a08ada; origin/main bfd9009
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: hello storage store_prune samples
- Areas run: hello storage store_prune samples (all result files present; none NOT RUN)
- Baseline: f9d7571, 16 minutes old, `wax tests: 6771 ✓, 273 ✗ in 504 tests` (full suite)
- This run: `wax tests: 53 ✓, 0 ✗, 3 ⊘ skipped in 5 tests, 1732 s`
- Newly failing: none (0 ✗ lines)
- NEW failing lines: none
- Newly passing: none compared (the baseline's reds are in tests outside the asked areas)
- Skipped (environment): acceleration/gpu_f16.wax and graphics/meshlet_grid.wax (no libwgpu_native), sound/sound_kick_samples.wax (needs SDL3)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-f4e0dd77a486b0c3, 8.0M)
- Setup: 44 s; run: about 29 minutes (1732 s)
- Verdict: clean
