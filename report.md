# Cloud landing suite: land-cloud-fortyseventh-leap

## Setup warnings
none

- Branch: land-cloud-fortyseventh-leap, e578303 "test: the second group with the leap year proof"; first parent f63cbff; main 4323cfe
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: hello law_runs laws library
- Areas run: hello law_runs laws library (all had result files)
- Baseline: 59eb03c (3 hours old), `wax tests: 6737 ✓, 273 ✗, 23 ⊘ skipped in 504 tests` (whole suite; compared only on the files that ran)
- This run: `wax tests: 289 ✓, 1 ✗, 0 ⊘ skipped in 6 tests, 1704 s; failed: wax/test_library.sh`

## NEWLY FAILING (1)
✗ lib/time.proof.wax verifies: got verifier exited 1: error while executing at wasm backtrace: 0: <unknown>!Term(shape: Shape, hash: int, loose: int, holds_free: bool, holds_parameter: bool) → Term 1: placed_all(t: Term, depth: int, values: list<Term>) → Term ...
(the verifier traps; the test took 1449 s, "ran to its end")

NEW lines (test file not in baseline): none
NEWLY PASSING: 0 in the files that ran
Native wax built: no build error noted (hello green, 13 ✓)
Compiler packed: yes (wax1-1c419f516eb201c1, 8.0M)
Setup: 44 s; run: 28 min (1709 s)
