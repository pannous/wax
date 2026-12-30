# Landing suite: land-cloud-terminal-input-asked-3

## Setup warnings
none

INCOMPLETE: playground ran only to its kill; its tests did not run (killed at the memory cap)

- Branch: land-cloud-terminal-input-asked-3, 45c14a60, "test: the playground area again, killed at the memory cap in the run before"
- First parent: 59eddebb; main: 9917167b
- Areas asked: hello playground (from the commit's cloud-areas line); areas run: hello, playground (playground did not finish)
- Baseline: 9917167b, 20 min old: 6761 ✓, 274 ✗ in 504 tests (full suite)
- This run: wax tests: 13 ✓, 1 ✗, 0 ⊘ skipped in 2 tests, 101 s
- Hello: green (13 ✓, 10 s)

## Newly failing
- ✗ test_playground.sh ran to its end: got stopped
  guarded.sh: killed a runaway: it took 9.4 GB, past the cap of 9 GB (13 processes, largest 3.5 GB: wax web/playground/wax-lib/wax.wasm samples/sound/gpu_visualizer_warp.wax ...program.wasm). The cap was hit by the tree together; the test is red and the playground's own checks (e.g. "the page loads", which the baseline passes) never ran.

## NOT RUN
- The playground checks other than "ran to its end" produced no result lines.

NEW lines: 0. Newly passing: 0.
Native wax built: yes (tree compiler built, hello green). Compiler packed: yes (wax1-23eeb568297c4f9c, 8.0M). Setup: 37 s. Run: about 2 min.
