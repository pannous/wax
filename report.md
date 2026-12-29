UNFINISHED: no verdict — hello failed, the suite was not run.

# Cloud landing suite: land-cloud-unused-pure-value-count

## Setup warnings
none

- Branch: land-cloud-unused-pure-value-count, 69b8ce3 "test: count the hints of unused values"
- First parent: 7fd26c2; origin/main: ee3091e
- Areas: cloud-areas line present: hintcensus0 hintcensus1 hintcensus2 hintcensus3 hintcensus4 hintcensus5 (not run)
- Setup: 32 s. Toolchain installed fine.
- Hello (`test/wax/run.sh --wait hello`) FAILED. Its whole output (1 line, no summary line):

    wax1: this list has no item at this place

  The compiler build stopped at wax1 (the seed's wax0 beside the tree's types module is built, wax1 crashes); no build.log was left in data/wax-tests. Native wax build status: unknown (no log). Compiler not packed. Baseline compare not done.
- Run: none.
