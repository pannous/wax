# Cloud landing suite: land-cloud-verify-overwrites-signed

## Setup warnings
none

- Branch: land-cloud-verify-overwrites-signed 9a949f0 "fix: wax verify of a library file leaves the certificates signed with it as they are"; first parent 4f16e54; main 4f16e54
- Areas (from the commit's cloud-areas line). Areas asked: certificates check cli direct_run_proof_steps hello theory_verify 
- Areas run: hello certificates cli check theory_verify direct_run_proof_steps (all have result files; NOT RUN: none)
- Baseline: d15daec 57 minutes ago (full suite 6429 ✓, 288 ✗)
- Summary: wax tests: 391 ✓, 20 ✗, 0 ⊘ skipped in 10 tests, 3409 s; failed: wax/test_
- NEWLY FAILING: none (20 red lines, all by name also red in the baseline: test_cli_wanted, test_theory_verify, test_theory_verify_wanted)
- NEW lines: none. Newly passing: 0
- Native wax built: yes; compiler packed: yes (wax1-354cb47fda84d821)
- Setup+hello+run elapsed total: 3796 s; run about 57 min (3409 s)
