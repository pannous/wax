# Cloud landing run: land-cloud-stack-without-in-wasm

## Setup warnings
none

- Branch: land-cloud-stack-without-in-wasm, 8463559f, "test: the checker's proof on the stack as it lands"
- First parent: df6d41c5; main: ee3091e0 (origin/main short hash may differ; see git)
- Areas: from the commit's `cloud-areas:` line
- Areas asked: checker_proof hello
- Areas run: checker_proof hello (test_checker_proof.sh, test_hello.sh both have result files)
- Run summary: wax tests: 29 ✓, 0 ✗, 0 ⊘ skipped in 2 tests, 2598 s
- Baseline (ee3091e0, 2 hours old): wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests (full suite; neither test file is among its reds)
- Newly failing: none
- NEW lines: none
- Newly passing: 0 (no baseline red belongs to the files that ran)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-d73ecdfc67642bb3, 7.8M)
- Setup: 35 s
- Run: about 43 minutes (checker_proof's Lean check took 2591 s)
