# Cloud landing suite: land-cloud-block-kernel-no-place

## Setup warnings
none

Branch: land-cloud-block-kernel-no-place, 8ba0038 "test: the kernel's tests, with a fault: place"; first parent c7ed0fb; main 9358cf3.
Areas: from the commit's cloud-areas line (not the whole suite).
Areas asked: hello kernel_pitfalls_wanted proposition_refusals_wanted quotient_refusals_wanted theory theory_elaborate theory_elaborate_wanted theory_induction theory_logic theory_nested theory_recursors_wanted theory_subtypes theory_verify theory_verify_wanted universe_refusals_wanted 
Areas run: all asked ran; the run matches area names by prefix, so 33 test files ran (e.g. theory_arithmetic, theory_effects, theory_untyped besides the asked ones). No NOT RUN.
Baseline: 9358cf3 39 minutes ago (full suite 6170 ✓, 327 ✗)
Summary: wax tests: 551 ✓, 135 ✗, 0 ⊘ skipped in 33 tests, 1964 s
NEWLY FAILING: none (all 135 red test names are red in the baseline too).
NEW (file absent in baseline): none noted.
NEWLY PASSING: none within the files that ran (the raw comm count of 190 is baseline reds of files not run here).
run.sh flagged 2 reds not in test/reds.txt (both red in the baseline results): wax/test_proposition_refusals_wanted.wax: refl proves what computes to the same; wax/test_theory_arithmetic.wax: a bound no hypothesis gives is not Proved
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-d99644b263588468, 5.6M). Setup 34 s; run 33 min (1964 s).
