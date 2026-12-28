# Cloud landing suite: land-cloud-proved-char-condition

## Setup warnings
none

- Branch: land-cloud-proved-char-condition @ 1fb3909 "fix: wax proved runs a program that shows a text in a list or a map, its hex digits plain texts with no condition left"
- First parent: 44ee516; origin/main: 4f16e54
- Areas asked (cloud-areas line): hello check text_words texts_words texts text_row string_page char_page char_wanted type_wanted subtype_page theory_verify theory_effects effects certificates samples direct_run_proof_steps
- Areas run: the same (hello separately, green 13 ✓; 22 test files in the main run). Some test files in the run are the area's _wanted siblings.
- Baseline: d15daec, 61 minutes old: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests
- This run: wax tests: 725 ✓, 53 ✗, 3 ⊘ skipped in 22 tests, 5218 s
- Failed files: test_char_wanted, test_effects_wanted, test_type_wanted, wax/test_certificates.sh, wax/test_effects, wax/test_effects_refusals_wanted, wax/test_theory_effects, wax/test_theory_effects_wanted, wax/test_theory_verify, wax/test_theory_verify_wanted, wax/test_type_wanted

## Newly failing (by name, vs baseline)
✗ test_certificates.sh exited 137
✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of , last in: .../wax-seed/verify.wasm --seed ...
(all other 51 red lines are also red in the baseline; the baseline did not fail test_certificates.sh)
Note: job-slot.sh reported waiting 600 s for the two slots held by verify.wasm/check.wasm, so certificates may be slow here rather than broken.

## NEW lines (test file absent from baseline): none
## Newly passing: not computed per file (baseline covers the whole suite; only the ran files matter); no sign of any in the ran files.
- Native wax built: yes (hello green)
- Compiler packed: yes (7.3M, wax1-ba9995cb594a198e)
- Setup: 41 s; run: ~87 min (5218 s)
- Samples: ran
