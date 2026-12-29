INCOMPLETE: functions classes enums maps effects theory theory_arithmetic theory_induction theory_values theory_verify (no test_<area>.wax or test/wax/test_<area>.sh exists on this branch; run.sh said "no test of classes")

# Landing suite: land-cloud-facts-carried-once

## Setup warnings
none

- Branch: land-cloud-facts-carried-once, bbc191d, "perf: the facts a rebuilt node takes from its original are added at once, not by a new node for each"
- First parent: 4bca12b8; main: 4bca12b
- Areas: from the commit's cloud-areas line
- Areas asked: certificates classes effects enums equality_page errors functions hello laws_page library lists maps matching optional_page packages proof_page reflection_page rules samples texts theory theory_arithmetic theory_induction theory_values theory_verify 
- Areas run: hello lists texts matching errors samples rules library packages reflection_page optional_page equality_page proof_page laws_page certificates
- Baseline: c3c3cc1, 30 minutes old (main's full-suite results)
- Summary: wax tests: 815 ✓, 1 ✗, 3 ⊘ skipped in 23 tests, 4032 s; failed: test_errors_wanted.wax
- Baseline summary: wax tests: 6568 ✓, 287 ✗, 23 ⊘ skipped in 502 tests, 12255 s
- NEWLY FAILING: none. The one ✗ ("effects of a function that can fail name Fail, try removes it", in test_errors_wanted.wax) is also red in the baseline.
- NEW lines (test files the baseline lacks): none
- NEWLY PASSING: 0
- Samples folder: present; test_samples.sh ran.
- NOT RUN: none of the asked test files that exist. The ten missing areas above have no test files.
- Native wax built: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes, wax1-636699a85d073cf4, 7.8M
- Setup: 46 s; run: 67 min (4032 s). Slot waits of about 10 min and 3 killed guarded tests were seen; their tests ended with results.
