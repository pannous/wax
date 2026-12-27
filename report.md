# Cloud landing suite: land-cloud-block-kernel-no-id

## Setup warnings
none

Branch: land-cloud-block-kernel-no-id 6986178 — test: the kernel's tests, with a fault: id
First parent: c7ed0fb; main: 145ae3f
Areas: from the commit's cloud-areas line (not the whole suite)
Areas asked: hello kernel_pitfalls_wanted proposition_refusals_wanted quotient_refusals_wanted theory theory_elaborate theory_elaborate_wanted theory_induction theory_logic theory_nested theory_recursors_wanted theory_subtypes theory_verify theory_verify_wanted universe_refusals_wanted 
Areas run: all asked ran ('theory' expands to every test_theory_* file; 33 test files); none under NOT RUN
Baseline: 6e73e9a 2 hours ago chore: wax full suite 6144 ✓, 320 ✗ in 493 tests, census total	46 of 200 files typed whole, 7285
Summary: wax tests: 551 ✓, 135 ✗, 0 ⊘ skipped in 33 tests, 1964 s; failed: wax/test_kernel_pitfalls_wanted.wax wax/test_pro
Baseline summary: 6144 ✓, 320 ✗ in 493 tests

NEWLY FAILING (2):
✗ a bound no hypothesis gives is not Proved
✗ refl proves what computes to the same
  full: ✗ refl proves what computes to the same: got "certificates: 0 hit, 168 unasked, 519 kernel changed, ... four: Proved", expected "four: Proved"
  full: ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 205 unasked, 545 kernel changed, ... unbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
(both: an extra 'certificates: ...' output line; both are also in test/reds.txt's 'regressions, red and not in test/reds.txt')
NEW lines (file absent from baseline): 0 identified; 133 other reds are red in the baseline too
NEWLY PASSING: 0
Native wax built: yes (hello green); compiler packed: yes (wax1-494831cc42e31926, 5.6M)
Setup: 46 s; run: 32 min
