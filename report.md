# Cloud landing suite: land-cloud-native-class-equality

## Setup warnings
none

- Branch: land-cloud-native-class-equality, 3c3b4a9 "chore: cloud run of native-class-equality on main"; first parent e7955bd; main 00c6397
- Areas: from the commit (cloud-areas line), not the whole suite. Areas asked: equality equality_page functions list lists native. Areas run: the same (15 tests, all result files present). Nothing NOT RUN.
- Baseline: 7293cbc, 2 hours old (full suite 6429 ✓, 288 ✗ in 501 tests)
- Summary: wax tests: 731 ✓, 4 ✗, 3 ⊘ skipped in 15 tests, 1520 s (baseline: whole suite, not comparable by count)
- NEWLY FAILING: none. The 4 reds are all already red in the baseline:
  - To square_english a number: return it times it (nothing defines square_english)
  - after to a definition head needs no parentheses (no add_to takes (int, int))
  - an English To definition, as to defines (nothing defines square_english)
  - functions are equal when they give equal results for every argument: got no, expected yes
- NEW lines (test files absent from baseline): 0
- Newly passing: not determined per file (baseline lines carry no file); none of this run's reds are fixed vs baseline.
- Native wax built: hello green with the tree's compiler (no build errors seen). Compiler packed: yes (wax1-332c0b2eee7aafd8, 7.3M).
- Setup 44 s; run about 26 min.
