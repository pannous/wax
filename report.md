# Cloud landing run: land-cloud-main-playground-memory

## Setup warnings
none

- Branch: land-cloud-main-playground-memory 91532aaf "test: plain main, the playground area alone, to see whether it passes the memory cap"
- First parent: 9917167b; origin/main: 9917167b
- Areas: from the commit line `cloud-areas: hello playground` (not the whole suite)
- Areas asked: hello playground; Areas run: hello playground (wax/test_playground.sh ran, but was killed)
- Baseline: 9917167b "chore: wax full suite", 30 minutes old (6761 ✓, 274 ✗ in 504 tests). Baseline's playground lines are green.
- This run: `wax tests: 13 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 89 s; failed: wax/test_playground.sh`
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-7ba98f9ae6604492, 8.0M). Setup: 39 s. Run: about 1.5 min.

## NEWLY FAILING
- ✗ test_playground.sh exited 137
- ✗ test_playground.sh ran to its end: got stopped after 0 minutes, guarded.sh: killed a runaway: it took 9.5 GB, past the cap of 9 GB. The tree took it together, no process past the cap alone (10 processes; the largest, 3.5 GB: wax .../web/playground/wax-lib/wax.wasm samples/sound/gpu_visualizer_warp.wax ...

The playground test still passes the 9 GB memory cap on no branch change: it hit 9.5 GB while compiling several samples in parallel (about 3.5 GB the largest). Its other assertions did not run ("the page loads" etc. are missing).

NEW lines: 0. Newly passing: 0.
