# Cloud landing suite: land-cloud-fortyfifth-queue

## Setup warnings
none

- Branch: land-cloud-fortyfifth-queue, 461be699 "test: the whole queue on main 0778fa06"; first parent 13efd98c; main 0778fa06
- Areas: cloud-areas line present (not the whole suite). Areas asked: certificates class_written cli draw element_wise guarded hello image json keys library lists native operators samples shown_frames template theory toml yaml . Areas run: all of them (every asked area has result files).
- Baseline: 59eb03c5, 2 hours old (full suite): 6737 ✓, 273 ✗, 23 ⊘ in 504 tests
- This run: wax tests: 1585 ✓, 112 ✗, 6 ⊘ skipped in 58 tests, 595 (58 tests; 112 ✗ lines, mostly *_wanted / theory reds also red in baseline)
- NEWLY FAILING (1): ✗ lib/markup.laws.wax verifies: got verifier exited 1: certificates: 1845 hit, 1203 unasked, 0 kernel changed, 0 axiom gone, 4 type changed, 0 value changed, 0 other question  (file wax/test_library.sh, not in baseline's failed list)
- NEW lines (file absent from baseline): none
- Newly passing by name: 3 (baseline holds reds of files not run, so the raw 160 is inflated): Exists eliminates into Prop only: its witness stays inside proofs; a universe never holds itself; levels do not include each other
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (/tmp/build.tar.xz, 8.0M)
- Setup: 29 s; run: 99 min
