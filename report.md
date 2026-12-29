# Cloud landing suite: land-cloud-axioms-and-runtime

## Setup warnings
none

Branch: land-cloud-axioms-and-runtime, a0403c2, "test: the axioms of used files with the runtime's own constants"; first parent b0096bf; main 449507e.
Areas: from the commit's cloud-areas line (not the whole suite).
Areas asked: hello certificates verified_build theory theory_arithmetic theory_connectives theory_effects theory_elaborate theory_induction theory_logic theory_measures theory_nested theory_overloads theory_prelude_checked theory_prelude_numbers theory_proof_steps theory_statements theory_subtypes theory_untyped theory_values theory_verify direct_run_proof_steps check samples types rules functions functions_calls dynamic language_proof
Areas run: same (50 test files ran; per-file NOT RUN check not done in detail).
Baseline: 77f89e7, 3 hours old (main test/results.txt, whole suite).
Summary: wax tests: 1227 ✓, 117 ✗, 3 ⊘ skipped in 50 tests, 4687 s; failed: test_functions_wanted.wax wax/test_ce
Baseline summary: wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 11403 s; failed: test_R_wanted.wax test_agnostic_wa

NEWLY FAILING (by test name, 5):
✗ a bound no hypothesis gives is not Proved
✗ a function that gives nothing is no map's, at the user's line
✗ a proof by a module's axioms turns no certificate down in the next run
✗ a second wax verify of a law found by searching turns no certificate down
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with
(also listed by the run as regressions not in test/reds.txt: wax/test_certificates.sh x2, wax/test_functions.wax, wax/test_language_proof.sh, wax/test_theory_arithmetic.wax)
NEW lines (files absent from baseline): none identified.
Newly passing: baseline is whole-suite so the count (175) is not meaningful for an areas run; the run itself reports 7 fixed in test_theory.wax / test_theory_verify.wax.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (/tmp/build.tar.xz 7.8M).
Setup: 32 s. Run: 78 min.
