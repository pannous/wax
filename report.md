# Cloud landing suite: land-cloud-sorted-set-a

## Setup warnings
none

(Note: the push that fired this run was land-cloud-block-denotes; per the rules the newest unclaimed branch, land-cloud-sorted-set-a, was taken. block-denotes is still unclaimed.)

- Branch: land-cloud-sorted-set-a, ba6c49fb, "chore: cloud run of sorted-set-ranges on main"; first parent not fetchable (shallow clone); origin/main 7538b473
- Areas: from the commit's cloud-areas line. Areas asked: call_page collections functions functions_calls library_page random rules samples sorted. Areas run: all of them (15 test files, none missing)
- Baseline: d6b0483b, 31 minutes old, whole suite: 6591 ✓, 281 ✗ in 502 tests
- This run: wax tests: 360 ✓, 4 ✗, 3 ⊘ skipped in 15 tests, 1791 s
- Samples ran (every sample with a kept text prints it ✓)

## Newly failing
- ✗ test_sorted.wax compiled and ran — NEW (baseline holds no test_sorted file); red and not in test/reds.txt

## NEW lines by file
- test_sorted.wax: 1

## Old reds (also in baseline, test_functions_wanted.wax)
- To square_english a number ... (nothing defines square_english)
- after to a definition head needs no parentheses (no add_to takes (int, int))
- an English To definition, as to defines

## Newly passing
0 in the compared files (baseline reds of these files still red)

- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-f1b729cefad11ab9, 7.8M)
- Setup: 54 s; run: ~30 min
