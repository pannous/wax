UNFINISHED: no verdict — /tmp/run.txt never printed the "wax tests: " summary line (the runner exited after "the checks of 6 tests run"); all 6 shard files exist, each red with HINTFAIL/HINT lines.

# Landing suite: land-cloud-unused-count

## Setup warnings
none

- Branch: land-cloud-unused-count 15f7ca2e "test: count the hints of unused values"; first parent 2be4278f; main d6b0483b
- Areas (from commit cloud-areas line): hintcensus0..hintcensus5. Areas asked = areas run (6 result files).
- Baseline: d6b0483b 53 min old, holds no hintcensus tests; all 69 red lines here are NEW (hintcensus0-5), 6 HINTDONE shards report 7-12 files not compiled each.
- Hello green (13 ✓), native wax built: yes (hello ok), compiler packed: yes (wax1-4eb7d13d40db1a2f, 7.8M). Setup 47 s.
- Note: the trigger named land-cloud-unused-hint; the newest unclaimed branch was unused-count, so that one ran.
- Hint failures include "unused pure function value" in test_dynamic, test_signals, test_variable_page, test_binding, samples/modules (HINT lines) plus many HINTFAIL of *_wanted tests and wax/types files.
