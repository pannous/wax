# Cloud landing suite: land-cloud-shipped-9

## Setup warnings
none

- Branch: land-cloud-shipped-9, a8e075b1, "test: the cloud's run of shipped-9"
- First parent: 2152ac97; origin/main: e135642d
- Areas: cloud-areas line present (not the whole suite)
- Areas asked: language_proof checker_proof laws_proof
- Areas run: language_proof checker_proof laws_proof (test/wax/test_<area>.sh, 3 tests)
- Baseline: e135642d 84 minutes ago; wax tests: 6709 ✓, 273 ✗, 23 ⊘ skipped in 504 tests, 9938 s; failed: test_R_wanted.wax test_agnostic_wan
- Summary: wax tests: 38 ✓, 24 ✗, 0 ⊘ skipped in 3 tests, 3552 s; failed: wax/test_checker_proof.sh wax/test_language_proof.sh 
- Native wax built: yes (hello green; installed toolchain used)
- Compiler packed: yes (wax1-83481af803a19407, 8.0M)
- Setup: ~296 s (toolchain+hello+pack); run: ~59 min

## Newly failing: none by name vs baseline in the strict sense
The baseline holds no test/wax/test_*_proof.sh files, so every red line is NEW (24 lines: checker_proof 23, language_proof 1). laws_proof: all green.
Lean error in checker_proof (first): kept_constants.lean:200:7 "Tactic `split` failed: Could not split an `if` or `match` expression"; matching.lean:32:18 "Insufficient number of fields for ⟨...⟩". The other checker_proof reds follow from the failed Lean build; language_proof's red is the heap-runtime theorem.
Newly passing: 0
NOT RUN: none
