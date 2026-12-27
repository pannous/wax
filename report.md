# Landing suite: land-cloud-language-stack

## Setup warnings
none

- Branch: land-cloud-language-stack, 7e2f670, "chore: cloud run of language-stack"; first parent 2310806; main 1bf7477
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: checker_proof language_proof
- Areas run: checker_proof language_proof (result files test_checker_proof.sh.txt, test_language_proof.sh.txt present)
- Baseline: 021e2af, 2 hours old (full suite 6295 ✓, 309 ✗); neither area had failing lines there
- This run: wax tests: 36 ✓, 0 ✗, 0 ⊘ skipped in 2 tests, 4387 s
- NEWLY FAILING: none. NEW failing lines: none. NEWLY PASSING: 0 (no failing lines in base for these tests)
- Native wax built: hello green (13 ✓), no build errors noted
- Compiler packed: yes (wax1-93eb03a26f2b8960, 6.8M)
- Setup: 40 s; run: ~75 min (the wax summary reports 4387 s, includes restart of one job)
- Note: first pick attempt was land-cloud-after-freeze, already claimed by another run (my fetch was stale); re-picked language-stack, whose claim I pushed.
