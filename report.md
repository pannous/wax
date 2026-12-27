# Landing suite: land-cloud-shown-function

## Setup warnings
none

- Branch: land-cloud-shown-function a45f1a1 "chore: cloud run of shown-function"; first parent 4f4063b; main f386dc2
- Areas (from the commit's cloud-areas line): functions_calls lambda_page reflection samples cli native
- Areas asked: functions_calls lambda_page reflection samples cli native
- Areas run: all of them (11 test files, samples included; test_samples.sh ran to its end, 1726 s)
- Baseline: 28cd9d7 (2 hours old) "wax full suite 6249 ✓, 311 ✗ in 497 tests"
- This run: wax tests: 393 ✓, 2 ✗, 6 ⊘ skipped in 11 tests, 2087 s
- NEWLY FAILING: none (both reds are also in the baseline)
- Reds (old):
  - ✗ f.name: got line 26:18: nothing defines name, neither as a function nor as a field of function ... expected it compiles (test_reflection_wanted)
  - ✗ an error in the debug build mode names its file and line: got no, expected yes (wax/test_cli_wanted)
- NEW lines: none
- Newly passing: 0 within these files (the comm count of 307 is baseline reds of files not run)
- Native wax built: yes (hello green); compiler packed: yes (wax1-c3d72f47e7dc7902, 5.8M)
- Setup: 36 s; run: ~35 min
