# Cloud landing suite: land-cloud-law-library-value

## Setup warnings
none

- Branch: land-cloud-law-library-value, fcb52f8, "test: the proof areas with trials over any"; first parent 68aa62a; main bad3e8e
- Areas: cloud-areas line present (not the whole suite). Areas asked: certificates checker_proof direct_run_proof_steps functions_calls json law_runs laws_page laws_wanted modules modules_wanted proof_page proof_refusals_wanted proof_wanted proposition_page proposition_wanted rules samples shared_library subtype_laws theory theory_* verified_build yaml 
- Areas run: the same, with `theory_*` expanded by hand to the 28 test/wax/test_theory_*.wax files, because run.sh refuses the literal glob ("no test of theory_*"). 52 tests ran; samples ran.
- Baseline: ee3091e (65 min old, full suite): wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 1
- This run: 
- NEWLY FAILING: none (this run's 135 red names are all red in the baseline too)
- NEW lines (test files absent from the baseline): none found
- Newly passing: not meaningful. The baseline covers the whole suite and this run only these areas, and the result lines carry no file names. Raw count was 152, mostly tests outside the areas.
- Native wax built: yes. Compiler packed: yes (7.2M).
- Setup: 34 s. Run: 184 min. Slow job slots: lean and check.wasm jobs held the slots for over 600 s, and the run took about 3 h.
- 3 tests named in the run's fixed-list as green now: test_proof_refusals_wanted, test_theory, test_theory_verify.
