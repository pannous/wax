# Cloud landing suite: land-cloud-list-add

## Setup warnings
none

- Branch: land-cloud-list-add, 01752e42, "cloud test of list-add"; first parent 941208e8; main 941208e8
- Areas: from the commit's cloud-areas line (31 areas, asked = run; every asked area has a result file). Areas asked: see commit; Areas run: all 31 (43 tests)
- Baseline: de771e88, 10 minutes old (full suite): wax tests: 6762 ✓, 276 ✗, 22 ⊘ in 504 tests
- This run: wax tests: 1174 ✓, 112 ✗, 3 ⊘ skipped in 43 tests, 8944 s; failed: wax/tes ... 8944 s (~149 min)
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (/tmp/build.tar.xz, 8.0M). Setup: 61 s.

## NEWLY FAILING (4, all lib/*.laws verification)
- ✗ lib/encoding.laws.wax verifies: got verifier exited 1: refused by argument type: ·at_most_same(·ups(#(walked(Range(0, int.div((list.count(int, bytes(t)) + BYTES_PER_GROUP) - 1, BYTES_PER_GROUP) - 1))))) is a ·at_most(...
- ✗ lib/list.laws.wax verifies: got verifier exited 1: refused by argument type: ·at_most_same(·ups(#(walked(Range(0, int.div((list.count(int, xs) + n) - 1, n) - 1))))) is a ·at_most(...
- ✗ lib/matrix.laws.wax verifies: got verifier exited 1: certificates: 729 hit, 419 unasked, 0 kernel changed, 0 axiom gone, 0 type changed, 2 value changed, 0 other question...
- ✗ lib/text.laws.wax verifies: got verifier exited 1: refused by argument type: ·at_most_same(·ups(#(walked(Range(0, ...

NEW lines (file absent from baseline): none found by name comparison.
NEWLY PASSING: 166 (inflated: baseline covers the whole suite, not only the areas run; not filtered per file).
