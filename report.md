# Cloud landing suite: land-cloud-block-kernel-no-names

## Setup warnings
none

- Branch: land-cloud-block-kernel-no-names, 18a9a93 "test: the kernel's tests, with a fault: names"; first parent c7ed0fb; main 30820bf
- Note: the push that fired this run (land-cloud-refusal-shows-2) already had a cloud-claim, so the next free branch was taken.
- Areas: from the commit's cloud-areas line (hello kernel_pitfalls_wanted proposition_refusals_wanted universe_refusals_wanted quotient_refusals_wanted theory theory_nested theory_logic theory_elaborate theory_elaborate_wanted theory_induction theory_recursors_wanted theory_subtypes theory_verify theory_verify_wanted). Areas run: those plus the theory_* prefix matches, 33 tests, all with results.
- Baseline: 9358cf3, 34 minutes old (full suite): 6170 ✓, 327 ✗, 22 ⊘ in 494 tests
- This run: wax tests: 551 ✓, 135 ✗, 0 ⊘ skipped in 33 tests, 1411 s
- NEWLY FAILING (by name): none
- NEW lines (test files absent from baseline): none seen
- Newly passing: not computed per file (baseline covers the whole suite); 0 names red in baseline are absent from this run apart from files not run.
- Run's own "regressions, red and not in test/reds.txt" (2), both red in the baseline too, but with a different got text:
  - wax/test_proposition_refusals_wanted.wax: refl proves what computes to the same — got certificates line "0 hit, 168 unasked, 519 kernel changed, ..." (baseline: "476 hit, ... 1 axiom gone, 3 type changed")
  - wax/test_theory_arithmetic.wax: a bound no hypothesis gives is not Proved — got "certificates: 0 hit, 205 unasked, 545 kernel changed" (baseline: "493 hit, ... 1 axiom gone, 3 type changed")
  This branch changes the certificates line (all 0 hit, all kernel changed).
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (build.tar.xz, 9.6M)
- Setup: 28 s; run: about 24 minutes
