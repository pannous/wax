# Cloud landing suite: land-cloud-yaml-class-values-2

## Setup warnings
none

- Branch: land-cloud-yaml-class-values-2 ae62d62c "test: written dates read back"; first parent 5cf292dc; main b51367d3
- Areas: from commit (cloud-areas line). Areas asked: class_written yaml toml json json_class json_tools template map_helpers semver library. Areas run: the same (11 tests, all result files present).
- Baseline: ae2a9c8a, 3 hours old: 6715 ✓, 275 ✗ in 504 tests (full suite)
- This run: wax tests: 325 ✓, 1 ✗, 0 ⊘ skipped in 11 tests, 1575 s; failed: wax/test_library.sh
- NEWLY FAILING (1): ✗ lib/markup.laws.wax verifies: got verifier exited 1: certificates: 1887 hit, 1004 unasked, 0 kernel changed, 0 axiom gone, 4 type changed, 0 value changed, 0 other question
  (not red in baseline; also reported by the run as a regression not in test/reds.txt)
- NEW lines: none. Newly passing: none observed among the files that ran.
- Native wax built: yes (hello green, 9 s). Compiler packed: yes (/tmp/build.tar.xz, 7.9M). Setup 38 s; run ~26 min.
