# Cloud landing suite: land-cloud-third-once

## Setup warnings
none

- Branch: land-cloud-third-once 59bd841 "test: the module writer asks once which functions stay open"; first parent 0f17860; main 449507e (origin/main at fetch time)
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: hello library shared_library native packages own_words use_page cli law_runs laws laws_page theory_verify verified_build certificates samples functions_calls
- Areas run: all of them (hello run first, 13 ✓; the run's 20 test files include library_names_wanted, laws_wanted, cli_wanted, theory_verify_wanted, which the areas pull in). NOT RUN: none. Samples folder present and test_samples ran (4 ✓).
- Summary: wax tests: 913 ✓, 20 ✗, 6 ⊘ skipped in 20 tests, 4521 s
  Baseline (main test/results.txt, e5305cb, 9 min old, full suite): 6539 ✓, 287 ✗, 23 ⊘ in 502 tests
- NEWLY FAILING (by name, vs the baseline's reds): none. All 20 ✗ are reds in the baseline too:
  - wax/test_cli_wanted.wax: 1 (an error in the debug build mode names its file and line)
  - wax/test_theory_verify.wax: 15
  - wax/test_theory_verify_wanted.wax: 4
- NEW lines (file absent in baseline): none
- Newly passing: 1 (wax/test_theory_verify.wax: a proposition implies itself by the function giving its proof)
- Slow: the run took ~75 min; test_theory_verify jobs were killed by guarded.sh (job-slot waits of 600 s on verify.wasm held slots), their tests red.
- Native wax built: yes (hello green). Compiler packed: yes (build.tar.xz, wax1-71d0ed8887f6e485, 7.8M)
- Setup: 35 s; run: 75 min
