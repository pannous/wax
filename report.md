# Cloud landing suite: land-cloud-shader-values

## Setup warnings
none

- Branch: land-cloud-shader-values, a3191f63, "refactor: what a shader receives of a program has a type of its own"
- First parent: dd002240; origin/main: dd002240
- Areas: from the commit's cloud-areas line (13 areas: drawing samples frames library library_page playground shaders wgsl graphics_wanted fields_wanted generic_fields draw shown_frames). Areas asked = areas run; all ran (18 result files).
- Baseline: d9f45f19, 61 minutes old (full suite 6822 ✓, 272 ✗)
- This run: 307 ✓, 2 ✗, 5 ⊘ skipped in 17 tests, 3282 s (about 55 min)
- NEWLY FAILING: none. The 2 reds are also red in the baseline:
  - ✗ class aged { age as int }: got line 4:18: a class member is a field ... , expected it compiles (test_fields_wanted)
  - ✗ a field drawn on the graphics card is read back on the CPU: got 0, expected 1 (test_graphics_wanted)
- NEW lines (test files missing from baseline): none
- Newly passing: not counted for this areas run (the baseline's other reds are outside the ran files). The run printed "fixed, green now": wax/test_playground.sh: the page loads.
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-378925d6d8affc8a, 8.0M)
- Setup: 49 s
- Note: the first branch chosen, land-cloud-download-retry, turned out to be claimed by another run (push said up-to-date), so it was skipped.
