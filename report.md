# Cloud landing suite: land-cloud-default-param-value-a

## Setup warnings
none

- Branch: land-cloud-default-param-value-a ffc83a8 "chore: cloud run of default-param-function-value on main"; first parent d40c153; main 449507e
- Areas: cloud-areas line (19 areas). Areas asked = areas run (all have result files; samples ran, its test file has 0 red).
- Baseline: fd740ae (4 hours ago) "fix: profile-verify.sh sets the library's values..." — 6444 ✓, 289 ✗, 23 ⊘ in 501 tests
- This run: 1474 ✓, 92 ✗, 3 ⊘ in 39 tests, 2121 s (~36 min)
- NEWLY FAILING (1): ✗ a function that gives nothing is no map's, at the user's line   (wax/test_functions.wax; run.txt: "regressions, red and not in test/reds.txt")
- NEW lines (file absent from baseline): none
- Newly passing among files run: 1 (emit-infers-type); also "fixed, green now": test_subtype_wanted "the type of i names the argument before it", wax/test_theory_verify "a proposition implies itself by the function giving its proof"
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (7.8M). Setup 32 s.
- Other red files are in the baseline (known reds).
