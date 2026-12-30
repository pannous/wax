# Cloud landing suite: land-cloud-yaml-class-values

## Setup warnings
none

- Branch: land-cloud-yaml-class-values, 0e317498, "test: classes written as YAML, TOML, JSON and templates"
- First parent: a07aaa4e; main: b51367d3
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: class_written yaml toml json template map_helpers library semver. Areas run: the same (11 test files, incl. hello).
- Baseline: ae2a9c8a (3 hours old), full suite: wax tests: 6715 ✓, 275 ✗, 23 ⊘ skipped in 504 tests, 1
- This run: wax tests: 324 ✓, 1 ✗, 0 ⊘ skipped in 11 tests, 1976 s; failed: wax/test_l
- NEWLY FAILING (1): ✗ lib/markup.laws.wax verifies: got verifier exited 1: certificates: 1887 hit, 1004 unasked, 0 kernel changed, 0 axiom gone, 4 type changed, 0 value changed, 0 other question (in wax/test_library.sh; the line is not in the baseline, and the tree's test/reds.txt does not list it)
- NEW lines (file not in baseline): 0
- NEWLY PASSING: none among the files that ran (the baseline's other reds belong to files outside the areas)
- Native wax built: hello ran green (13 ✓), no build errors noted
- Compiler packed: yes (wax1-876fa5fc8120e21d, 7.9M)
- Setup 69 s; run about 33 minutes (1976 s)
