# Cloud landing suite: land-cloud-joined-twentythree

## Setup warnings
none

- Branch: land-cloud-joined-twentythree f296e26 "test: field-read-back and refusal-shows on the batch"; first parent 8a75fb5; main 67aa4c4
- Areas: cloud-areas line present (asked: hello wgsl graphics_wanted shaders draw splats drawing samples theory_verify); Areas run: the same 12 test files (samples ran)
- Baseline: 505f0d9, 83 minutes old, full suite: wax tests: 6220 ✓, 320 ✗, 22 ⊘ skipped in 497 tests, 7
- Summary: wax tests: 257 ✓, 21 ✗, 4 ⊘ skipped in 12 tests, 2729 s; failed: test_graphics_wanted.wax wax/test_theory_verify.w
- NEWLY FAILING (by name vs baseline): none. Note the run itself flags as not in test/reds.txt: "test_graphics_wanted.wax: a field drawn on the graphics card is read back on the CPU: got 0, expected 1" (it is also red in the baseline results by name). theory_verify / theory_verify_wanted red lines (law/by/proof refusals) are also red in the baseline.
- NEW lines in files baseline lacks: none noted
- Newly passing vs baseline, among files that ran: not meaningful (baseline names of files not run counted: 297)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-9f2acb0558d6ab60, 5.7M)
- Setup 35 s; run ~45 min (2729 s)
