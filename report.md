# Cloud landing suite: land-cloud-playground-memory-samples

## Setup warnings
none

- Branch: land-cloud-playground-memory-samples, d015b8e, "test: how much memory the playground's build and what runs beside it take, sampled; never to land"
- First parent: 76d0bc9; origin/main: ff2464e
- Areas: from the commit's cloud-areas line. Areas asked: hello playground. Areas run: hello playground (test_hello.sh, test_playground.sh; test_memory_samples.txt also present as a result file of the branch's own test).
- Baseline: e02caed, 21 minutes old (full suite 6762 ✓, 276 ✗ in 504 tests)
- This run: 19 ✓, 0 ✗, 1 ⊘ skipped in 2 tests, 872 s (baseline: 6762 ✓, 276 ✗, 22 ⊘)
- NEWLY FAILING: none
- NEW lines (test file not in baseline): none (the memory-sampling output is not a test result)
- NEWLY PASSING: 1: wax/test_playground.sh: the page loads (red in baseline)
- Skipped: the tour in the page (no browser here)
- Notes: the run printed three "Killed" lines from test/wax/run.sh (guarded one_test children, incl. a playground web/playground/build.sh), yet no test went red. The branch commit says "never to land": it samples memory.
- Native wax built: yes (hello green, 13 ✓ in 9 s). Compiler packed: yes (8.0M).
- Setup: 334s before the run (toolchain + hello + pack); run about 14.5 minutes.
