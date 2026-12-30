# Landing suite: land-cloud-terminal-input-asked-2

## Setup warnings
none

- Branch: land-cloud-terminal-input-asked-2 @ 71200219 "test: a program at a terminal says what it is at once"; first parent fc566fd0; origin/main d8975a19
- Areas: from the commit's cloud-areas line. Areas asked: certificates cli files hello native playground self terminal . Areas run: hello native cli files terminal certificates self playground (all had result files).
- Baseline: 9917167b (8 min old at check, full suite): wax tests: 6761 ✓, 274 ✗, 23 ⊘ in 504 tests
- This run: wax tests: 304 ✓, 2 ✗, 4 ⊘ skipped in 10 tests, 3262 s
- NEWLY FAILING (2, both one cause):
  - ✗ test_playground.sh exited 137
  - ✗ test_playground.sh ran to its end: got stopped after 0 minutes, guarded.sh: killed a runaway: it took 10.0 GB, past the cap of 9 GB (tree of 10 processes; largest 3.7 GB: wax compiling samples/sound/gpu_visualizer_warp.wax). Likely the cloud sandbox's memory, not the branch's change; the baseline ran on the Mac.
- NEW lines: none. Newly passing: 0 within the areas run (the 272 the whole-suite diff showed are other areas not run).
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-17702f58430e7154, 8.0M). Setup 65 s; run ~54 min (certificates the slowest).
