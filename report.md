# Cloud landing suite: land-cloud-plain-records-b

## Setup warnings
none

- Branch: land-cloud-plain-records-b, c3a4352, "chore: cloud run of plain-records on main"; first parent 86541a0; main e135642
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: csv library_page net powershell samples tables url 
- Areas run: url net csv powershell library_page tables samples (all 7 test files have results)
- Baseline: e135642, 2 hours old: full suite 6709 ✓, 273 ✗ in 504 tests
- This run: wax tests: 56 ✓, 0 ✗, 3 ⊘ skipped in 7 tests, 1445 s
- NEWLY FAILING: none. NEW lines: none. Newly passing: not counted (no red lines in this run)
- Skipped: gpu_f16, meshlet_grid (no libwgpu_native), sound_kick_samples (needs SDL3)
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-6a3c3a90582c90bd, 7.7M)
- Setup ~ 29 min total elapsed incl. toolchain and hello; run 24 min
