# Cloud landing suite: land-cloud-block-kernel-no-cases

## Setup warnings
none

Branch: land-cloud-block-kernel-no-cases, 1713ed0 "test: the kernel's tests, with a fault: cases"; first parent c7ed0fb; origin/main 145ae3f.
Areas: from the commit's `cloud-areas:` line (15 areas; the run expanded to 33 test files, the theory_* family included).
Areas asked: hello kernel_pitfalls_wanted proposition_refusals_wanted universe_refusals_wanted quotient_refusals_wanted theory theory_nested theory_logic theory_elaborate theory_elaborate_wanted theory_induction theory_recursors_wanted theory_subtypes theory_verify theory_verify_wanted
Areas run: all asked ones had result files (data/wax-tests/wax/test_<a>.wax.txt, test_hello.sh.txt); nothing NOT RUN. Run finished with its summary line.
Samples: not asked, not run.

Baseline: 6e73e9a, 2 hours ago (full suite: 6144 ✓, 320 ✗ in 493 tests).
This run: 551 ✓, 135 ✗, 0 skipped in 33 tests, 2005 s.

## NEWLY FAILING (2, by test name; both in files that ran)
- ✗ refl proves what computes to the same: got "certificates: 0 hit, 168 unasked, 519 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"  (wax/test_proposition_refusals_wanted.wax)
- ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 205 unasked, 545 kernel changed, ... \nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"  (wax/test_theory_arithmetic.wax)
Both: an extra "certificates: ..." line is printed before the output (kernel changed 519/545), so the branch likely changes the kernel/certificate output.
Also red, in baseline too: "a proof by cases on its subject" / "two patterns deep" refuse with "unknown name: nothing defines k" (cases tests the branch adds).
NEW lines (file absent from baseline): none found.
Newly passing: not meaningful (baseline holds the whole suite; comparison by name gave 185, mostly files not run here).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-cd62e0148a96faa1, 5.6M). Setup: 30 s. Run: ~33 min (2005 s).
