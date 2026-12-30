# Cloud landing suite: land-cloud-page-paints-light

## Setup warnings
none

- Branch: land-cloud-page-paints-light 39778404 "chore: cloud run of the touched areas"; first parent d1e2016b; origin/main b51367d3
- Areas: from the commit's cloud-areas line (hello shaders wgsl julia julia_wanted julia_page image draw draw_wanted draw_elsewhere fields_wanted generic_fields keys shown_frames frames playground library_page samples graphics_wanted). Areas asked = areas run; none INCOMPLETE; no NOT RUN (all result files hold ✓/✗ lines). Samples folder present.
- Baseline: 59eb03c5, 29 minutes old, "wax tests: 6737 ✓, 273 ✗, 23 ⊘ in 504 tests" (whole suite)
- This run: wax tests: 120 ✓, 3 ✗, 5 ⊘ skipped in 20 tests, 2412 s; failed: test_fields_wanted.wax test_graphics_wanted.wax test_julia_wanted.wax
- NEWLY FAILING: none (all 3 reds are also red in the baseline)
- NEW lines (test file absent in baseline): none
- NEWLY PASSING: not determined (baseline holds the whole suite; per-file mapping not done). run.sh noted test_playground.sh "the page loads" as a recorded red now green.
- Native wax built: yes (tree's compiler wax1-b23982616f8d608d built from the seed). Compiler packed: yes (7.9M).
- Setup: 55 s; hello 9 s; run ~40 min (2412 s). One test (page_custom_event.wax) was killed by guarded.sh; run continued.
- Note: land-cloud-loop-simple (the triggering ref) was already claimed by another run; I ran the next unclaimed branch.
