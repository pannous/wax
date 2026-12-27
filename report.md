# Cloud landing suite: land-cloud-joined-seventeen

## Setup warnings
none

Branch: land-cloud-joined-seventeen f74e928 "chore: cloud run of the next ten branches on main 337c3c77, with format-not-stable and shader-error-place"; first parent e6c8e2d; main 337c3c7.
Areas asked: check cli comments_page format_wanted hello modules native playground reader rules samples types (a `cloud-areas:` run, not the whole suite)
Areas run: all 20 test files of those areas ran (data/wax-tests holds results for them). Samples folder present.
Baseline: 88a97ba (3 hours old), whole suite: 6144 ✓, 320 ✗ in 493 tests.
This run: wax tests: 677 ✓, 3 ✗, 7 ⊘ skipped in 20 tests, 2843 s; failed: wax/test_cli_wanted.wax wax/test_modules.wax

NEWLY FAILING: none (by name, all 3 reds were red in the baseline).
Red lines:
- ✗ wax --sandbox refuses a process: got 0, expected 1
- ✗ an error in the debug build mode names its file and line: got no, expected yes
- ✗ a compiled module and the program using it share the values of a file both use: got "0", expected "2"
NEW lines: none. Newly passing (ran files): `wax/test_playground.sh: the page loads` was reported "fixed, green now" (known red in test/reds.txt).
NOT RUN: none.
Native wax built: hello green with the tree's compiler (no build errors noted). Compiler packed: yes (wax1-df633d7cd85860c0, 5.7M).
Setup: 32 s. Run: ~47 minutes.
