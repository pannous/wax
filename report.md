INCOMPLETE: native (run.sh skipped test_native.sh: nothing under its watched paths changed since origin/main)

# Landing suite: land-cloud-no-foreign-c

## Setup warnings
none

- Branch: land-cloud-no-foreign-c, b50ef85, "test: no foreign.c"; first parent e4d04ed; origin/main 6a12497
- Areas asked: c callbacks foreign hello native (from the commit's cloud-areas line)
- Areas run: c callbacks foreign hello
- NOT RUN: test_native.sh
- Baseline: e5305cb (2 hours ago) full suite 6539 ✓, 287 ✗ in 502 tests
- This run: wax tests: 22 ✓, 0 ✗, 0 ⊘ skipped in 3 tests, 410 s (hello alone: 13 ✓, 0 ✗)
- Newly failing: none. NEW lines: none. Newly passing: none (compared only the files that ran).
- Native wax built: yes (hello green with the tree's compiler)
- Compiler packed: yes (wax1-0d40bccc170fb3c1, 7.8M)
- Setup: ~849 s including toolchain and hello; run: ~7 min
