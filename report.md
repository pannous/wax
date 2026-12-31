# Cloud landing suite: land-cloud-shader-values-by-shape-2

## Setup warnings
none

- Branch: land-cloud-shader-values-by-shape-2, 722c13a6, "chore: cloud run of the touched areas"
- First parent: c4bb056a (the clone could not fetch it; hash read from HEAD^1). main: hash not read; baseline commit f9d75711 (8 minutes old, full suite)
- Areas: cloud-areas line present, so only those areas ran
- Areas asked: wgsl shaders julia_page julia julia_wanted fields_wanted generic_fields complex graphics_wanted dsl_page dsl_wanted drawing playground samples
- Areas run: all 14 tests of these areas (test_wgsl, test_shaders, test_julia_page, test_julia, test_julia_wanted, test_fields_wanted, test_generic_fields, test_complex, test_graphics_wanted, test_dsl_page, test_dsl_wanted, test_drawing.sh, test_playground.sh, test_samples.sh). NOT RUN: none. Samples ran.
- Summary: wax tests: 91 ✓, 7 ✗, 5 ⊘ skipped in 14 tests, 1494 s
- Baseline summary: wax tests: 6771 ✓, 273 ✗, 22 ⊘ skipped in 504 tests (full suite)
- NEWLY FAILING: none (all 7 red lines are in the baseline by name: 4 in test_dsl_wanted, 1 each in test_fields_wanted, test_graphics_wanted, test_julia_wanted)
- NEW lines (test file not in baseline): none
- NEWLY PASSING: none by comparison; run.txt notes `wax/test_playground.sh: the page loads` as a known red that is green now
- Two tests were killed by scripts/guarded.sh during the run (see run.txt); their results are as the summary shows
- Native wax built: yes (hello green)
- Compiler packed: yes (wax1-3889e7e61d15a4dd, 8.0M)
- Setup: 27 s; run: 25 min
