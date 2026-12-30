# Cloud landing suite: land-cloud-loop-call-empties-b

## Setup warnings
none

- Branch: land-cloud-loop-call-empties-b, 665dd845, "chore: areas for the cloud"; first parent 1881c68b; main 5fd6f483
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: check global_write hello loops optional_page samples types 
- Areas run: check global_write hello loops optional_page samples types (all have result files with ✓ lines; NOT RUN: none)
- Baseline: 9917167b (16 minutes old, "chore: wax full suite"): wax tests: 6761 ✓, 274 ✗, 23 ⊘ skipped in 504 tests
- This run: wax tests: 276 ✓, 0 ✗, 3 ⊘ skipped in 11 tests, 1844 s
- Newly failing: none
- NEW lines: none
- Newly passing: 0 (the baseline has no red among these test files)
- Skipped (3): gpu_f16 and meshlet_grid (no libwgpu_native), sound_kick_samples (no SDL3)
- Samples folder present; samples ran green.
- Native wax: hello was green (13 ✓), no build errors noted
- Compiler packed: yes (wax1-4e1afb9ad0dcea92, 8.0M)
- Setup 56 s; run 31 min
