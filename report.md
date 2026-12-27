# wax landing suite (cloud): land-cloud-certificate-name-non-ascii-1

## Setup warnings
none

- Branch: land-cloud-certificate-name-non-ascii-1, 03f15fd "fix: a program or folder named with letters beyond ASCII keeps its certificates and runs under --sandbox"; first parent 67aa4c4; origin/main 67aa4c4
- Areas: cloud-areas line present: hello certificates sandbox cli files file modules errors (Areas asked = Areas run; all 12 test files have results)
- Baseline: 505f0d9, 2 hours old, whole suite: 6220 ✓, 320 ✗ in 497 tests
- This run: wax tests: 304 ✓, 4 ✗, 0 ⊘ skipped in 12 tests, 3047 s
- NEWLY FAILING: none (all 4 reds are in the baseline too):
  - ✗ try X except Y is the same fallback: got line 8:1: no check takes (text, Error or float, int)…
  - ✗ effects of a function that can fail name Fail, try removes it: got line 11:89: effects of divided…
  - ✗ an error in the debug build mode names its file and line: got no, expected yes
  - ✗ a compiled module and the program using it share the values of a file both use: got "0", expected "2"
- NEW lines: none. Newly passing among ran files: none
- Native wax built / hello green (13 ✓). Compiler packed (wax1-c4198eb5ab46112c, 5.7M). Setup 38 s. Run ~51 min (test_certificates.sh took most of it).
