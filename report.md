# Cloud landing suite: land-cloud-python-object-shown

## Setup warnings
none

- Branch: land-cloud-python-object-shown, 16a1854, "chore: cloud run of python-object-shown on main"; first parent db75f61; main 581bf9b
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: called_member direct_run_proof_steps dynamic lists native overloading property_page python_wanted rules samples untyped_member
- Areas run: all of them except native (test_native.sh skipped by run.sh: nothing under its paths changed since origin/main); all others ran. NOT RUN: test_native.sh (skipped by the harness, see above)
- Baseline: d15daec, 3 hours ago (full suite, 6429 ✓, 288 ✗)
- This run: wax tests: 384 ✓, 3 ✗, 3 ⊘ skipped in 15 tests, 2282 s
- NEWLY FAILING: none
- NEW (file not in baseline): none
- NEWLY PASSING: 0
- The 3 ✗ are in the baseline too (wax/test_overloading_wanted: own True := 0, case none, refl() refused naming the word; got no, expected yes)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-b541a614ab0ed586, 7.2M)
- Setup: 73 s; run: ~38 min (samples 1899 s)
