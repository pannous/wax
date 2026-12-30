# Cloud landing suite: land-cloud-linux-libpython-2

## Setup warnings
none

- Branch: land-cloud-linux-libpython-2, e5efc9f "test: linux-libpython in the cloud"; first parent ae64314; main ef27dbc
- Areas: from the commit's `cloud-areas:` line (not the whole suite).
- Areas asked: native python_wanted
- Areas run: native (test_native.sh), python_wanted (test_python_wanted.wax). Complete.
- Result: `wax tests: 203 ✓, 0 ✗, 3 ⊘ skipped in 2 tests, 1506 s`
- Baseline: e135642, 3 hours old, full suite `6709 ✓, 273 ✗, 23 ⊘ in 504 tests` (test_python_wanted and test_native are not in its failed list).
- NEWLY FAILING: none. NEW: none. NEWLY PASSING: none.
- Skipped in native: no static libwarp_wasmtime.a (standalone wax); root reads every file (unreadable machine code); SDL3 not in this setup (3 s sound).
- Python tests all passed on Linux (python_wanted 10+ lines ✓).
- Tree's native wax built: yes (hello green, 13 ✓ in 14 s). Compiler packed: yes (wax1-37841f0230048536, 7.9M).
- Setup: 2033 s including hello; run: ~25 min.
