# Cloud landing suite: land-cloud-window-without-gpu

## Setup warnings
none

- Branch: land-cloud-window-without-gpu, 19b1379 "chore: cloud run of the touched areas"
- First parent: 20e456c; main: b51367d
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: draw draw_elsewhere draw_wanted drawing events frames frames_wanted graphics_wanted hello image keys pga_draw playground samples shaders shown_frames sound sound_wanted timers timers_wanted 
- Areas run: all 20 asked (each has a result file)
- Baseline: ae2a9c8 (3 hours old) "wax full suite 6715 ✓, 275 ✗ in 504 tests"
- This run: wax tests: 155 ✓, 1 ✗, 9 ⊘ skipped in 21 tests, 2303 s; failed: test_graphics_wanted.wax
- Baseline summary: wax tests: 6715 ✓, 275 ✗, 23 ⊘ skipped in 504 tests, 16884 s
- NEWLY FAILING: none. The only red line ("a field drawn on the graphics card is read back on the CPU: got 0, expected 1") is also red in the baseline.
- NEW lines: none. NOT RUN: none. Samples ran (test_samples.sh green, 1592 s).
- Newly passing: 0 among the files that ran. wax/test_playground.sh "the page loads" printed as fixed, green now (also so in the baseline).
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-78fa3c13f04875e5, 7.9M).
- Setup: 47 s. Run: about 38 min.
