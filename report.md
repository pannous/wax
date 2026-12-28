# Cloud landing suite: land-cloud-proved-char-condition-3

## Setup warnings
none

- Branch: land-cloud-proved-char-condition-3 @ b5a0132, "fix: wax proved runs a program that shows a text in a list or a map, its hex digits plain texts with no condition left"
- First parent: 581bf9b; main: 581bf9b
- Areas: from the commit (cloud-areas line). Areas asked: char_page check hello subtype_page text_words theory_subtypes. Areas run: the same (hello separately: 13 ✓ 0 ✗). Nothing NOT RUN, nothing INCOMPLETE.
- Baseline: main's test/results.txt, d15daec 83 minutes old (full suite 6429 ✓, 288 ✗; census line failed on a duplicate NO_RESULT at 32efa78).
- Summary: wax tests: 244 ✓, 13 ✗, 0 ⊘ skipped in 7 tests, 689 s; failed: wax/test_theory_subtypes.wax wax/test_theory_subtypes_wanted.wax
- NEWLY FAILING: none (all 13 red lines are in main's baseline: 9 in test_theory_subtypes, 4 in test_theory_subtypes_wanted).
- NEW lines: 0.
- NEWLY PASSING: 0 (the 13 reds are the same as in the baseline).
- Native wax built: yes (hello green). Compiler packed: yes (wax1-5fe43c62f398835d, 7.2M).
- Run: 689 s (~11.5 min). Setup: not timed separately (about 7 min).
- Note: the first claim taken (land-cloud-certificates-check-unfixed) turned out to be claimed at the same moment by another run, so this run took the next free branch, not the one named in the webhook (land-cloud-widening-settles, still unclaimed).
