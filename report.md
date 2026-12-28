# Cloud landing suite: land-cloud-parts-of-texts

## Setup warnings
none

- Branch: land-cloud-parts-of-texts f95471f "test: the emitted code's theorems as they stand"; first parent 2125d1b; main 6899916
- Areas: from the commit's cloud-areas line: hello language_proof
- Areas asked: hello language_proof. Areas run: hello, language_proof (complete)
- Baseline: 6899916, 9 hours ago (chore: wax full suite). Its summary: 6281 ✓, 310 ✗, 23 ⊘ in 500 tests
- This run: wax tests: 15 ✓, 1 ✗, 0 ⊘ skipped in 2 tests, 789 s; failed: wax/test_language_proof.sh
- NEWLY FAILING: none by name. test_language_proof.sh is red in the baseline too (exited 137; "ran to its end" got stopped at the 60 min cap).
  Here: "✗ test_language_proof.sh ran to its end: got stopped" - guarded.sh killed a runaway: 9.2 GB, past the 9 GB cap (largest process 5.1 GB: lean -R . -o shared.olean shared.lean). So the proof test could not be judged on this box.
- NEW lines: none. NEWLY PASSING: 0
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-6210d603c5bb0735, 6.9M)
- Setup: 42 s; run: 13 min
