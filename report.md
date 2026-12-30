INCOMPLETE: native

## Setup warnings
none

# Cloud landing run
- Branch: land-cloud-linux-libpython, a72f519, "test: linux-libpython in the cloud"
- First parent: ef27dbc; main: ef27dbc
- Areas: from commit line `cloud-areas: native python_wanted`
- Areas asked: native python_wanted
- Areas run: python_wanted only (15 ✓, 0 ✗). NOT RUN: native — "test_native.sh not run: nothing under wax/extensions/native lib/native wax/core/emit wax/core/format.wax test/wax/test_native.sh changed since origin/main" (the branch has no diff against main in those paths; the run script skips it).
- Summary: wax tests: 15 ✓, 0 ✗, 0 ⊘ skipped in 1 tests, 6 s
- Baseline: e135642 (2 hours old): 6709 ✓, 273 ✗ in 504 tests (whole suite; python_wanted not compared in detail, no red lines in this run)
- Newly failing: none. NEW: none. Newly passing: 0 (no reds in this run).
- Native wax built: hello was green with the tree's compiler (13 ✓)
- Compiler packed: yes, /tmp/build.tar.xz (7.9M)
- Setup: 52 s; run: <1 min
