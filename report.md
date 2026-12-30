INCOMPLETE: native (test_native.sh was not run: run.sh runs it for an areas run only when native-related sources changed since origin/main)

# Cloud landing suite: land-cloud-storage-a

## Setup warnings
none

- Branch: land-cloud-storage-a, bbb004c8, "chore: cloud run of storage-keeps-lists on main"
- First parent: d02aa7bb; main: 5e42b956
- Areas asked (cloud-areas line): json native rules samples storage storage_wanted 
- Areas run: json, rules, samples, storage, storage_wanted (hello also)
- NOT RUN: test_native.sh
- Baseline: 59eb03c5, 3 hours old (full suite 6737 ✓, 273 ✗, 23 ⊘ in 504 tests)
- This run: wax tests: 154 ✓, 0 ✗, 3 ⊘ skipped in 8 tests, 1604 s
- Newly failing: none. NEW lines: 0. Newly passing: 0 (none of this run's tests was red in the baseline).
- Skipped (⊘): gpu_f16, meshlet_grid (no libwgpu_native), sound_kick_samples (needs SDL3)
- Native wax built: yes (hello green, 8 s). Compiler packed: yes (wax1-2bf683113ddb318d, 7.9M).
- Setup: 34 s; run: about 27 min.
