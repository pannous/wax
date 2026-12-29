# wax landing suite: land-cloud-line-division

## Setup warnings
none

- Branch: land-cloud-line-division 182ad23 "test: division without a helper, on the whole line"; first parent 8822213; main 6a12497
- Areas: from the commit's `cloud-areas:` line (20 areas), not the whole suite. Areas asked == areas run (25 test files incl. hello/samples/native; none missing). Samples folder present.
- Baseline: main's test/results.txt at 7a168eb, 4 hours ago (full suite: 6539 ✓, 287 ✗, 23 ⊘ in 502 tests)
- This run: 909 ✓, 26 ✗, 6 ⊘ skipped in 25 tests, 6201 s (~103 min). Failed files: test_certificates.sh test_checker_proof.sh test_native.sh test_operators_wanted.wax test_theory_arithmetic.wax test_theory_prelude_checked.wax test_theory_prelude_checked_wanted.wax test_theory_verify.wax test_theory_verify_wanted.wax
- Native wax built: yes (hello green). Compiler packed: yes (wax1-38983edf6185e653, 7.9M). Setup 38 s.
- guarded.sh killed a lean runaway (9.1 GB > 9 GB cap, program_part_4.olean) during the run; the job-slot waited 600 s on lean/verify slots.

## NEWLY FAILING (5, by name, vs the full baseline)
- ✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 171 unasked, 578 kernel changed, ... unbounded: FAILED, counterexa…"
- ✗ a proof by a module's axioms turns no certificate down in the next run: got 2
- ✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 166 unasked, 577 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question…
- ✗ test_checker_proof.sh ran to its end: got stopped (likely the guarded.sh memory kill)
- ✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 96 unasked, 534 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question…

(The certificate ones show "kernel changed" for every certificate: a cold cache/kernel-hash difference in the sandbox is possible; the 4h-old baseline may predate this.)

NEW lines (file absent from baseline): 0 identified. Newly passing: not meaningful for a subset run.
