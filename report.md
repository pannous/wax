# wax landing suite (cloud): land-cloud-words-passed-by-name

## Setup warnings
none

- Branch: land-cloud-words-passed-by-name, b1668dcd, "refactor: a function is passed by its name, and the only item of a list has a word"
- First parent: 1858f4ff; origin/main: 1858f4ff
- Areas asked: hello functions effects rules operators lambda events matching errors library packages reflection data proof_page theory_proof_steps certificates native samples (from the commit's cloud-areas line)
- Areas run: the same (39 tests, 36 result files; samples folder present, 43 entries)
- Baseline: 3813c600, 4 hours old, "chore: wax full suite 6663 ✓, 275 ✗ ... at 0e0eba4" (full suite, so only the names of this run's files were compared)
- This run: wax tests: 1268 ✓, 32 ✗, 6 ⊘ skipped in 39 tests, 8902 s
- Baseline: wax tests: 6663 ✓, 275 ✗, 23 ⊘ skipped in 503 tests, 12937 s

## NEWLY FAILING (5, all in test_certificates.sh / test_native.sh; all ✓ in the baseline)
- ✗ a proof by a module's axioms turns no certificate down in the next run: got 2
- ✗ a second wax verify of a law found by searching turns no certificate down: got certificates: 0 hit, 177 unasked, 572 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
- ✗ a standalone wax runs a program and verifies a file with no seed folder beside it: got Hello
- ✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: .../bin/wax .../bin/wax-seed/verify.wasm --s...
- ✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 107 unasked, 529 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question

Note: the certificate checks show "kernel changed" on every certificate and the certificates test hit the 3600 s cap, which may point to a seed/kernel mismatch or a slow Linux sandbox. The branch's diff is a compiler refactor (core/stage.wax), so a real cause is plausible.

## NEW lines (test file absent from the baseline): none
## NEWLY PASSING: 0
## Other
- NOT RUN: none
- Remaining reds (test_*_wanted, test_effects, effects_refusals_wanted, operators_wanted) are in the baseline too.
- The tree's native wax built: yes (no build errors noted)
- Compiler packed: yes (wax1-ccc55acafac0762b, 7.9M)
- Setup 45 s, hello 12 s, run about 150 min (8902 s of test time)
