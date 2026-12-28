# wax landing suite: land-cloud-kernel-bundle-2

## Setup warnings
none

- Branch: land-cloud-kernel-bundle-2 b7526c1 "test: the kernel bundle's areas"; first parent 884fc93; main 6899916
- Areas run (cloud-areas line present): hello checker_proof language_proof own_promise text_row proposition_refusals_wanted rules functions_calls direct_run_proof_steps samples. Areas asked: hello checker_proof language_proof own_promise text_row proposition_refusals_wanted rules functions_calls direct_run_proof_steps samples. All ran (11 test files had results).
- Baseline: 6899916, 12 hours ago, full suite 6281 ✓, 310 ✗, 23 ⊘ in 500 tests (census failed there)
- This run: 257 ✓, 8 ✗, 3 ⊘ skipped in 11 tests, 4478 s; failed: wax/test_checker_proof.sh wax/test_proposition_refusals_wanted.wax
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-dcabaa1a0be589d6, 7.1M). Setup 34 s; run 74 min.

## NEWLY FAILING (2, both reported by the run as "red and not in test/reds.txt")
- ✗ a checked declaration takes an id that is free or holds its promise, and what was declared before stays: got , expected added_is rests on Classical.choice, Quot.sound, propext
- ✗ refl proves what computes to the same: got "certificates: 0 hit, 123 unasked, 566 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"

## Other reds (also red in baseline): 6, in test_proposition_refusals_wanted (undecidable if/while, proof decides no data, False has no proof, excluded middle x2)
NEW lines (file not in baseline): 0. Newly passing: not counted (baseline holds the whole suite; run covered 11 files); language_proof and samples, red in baseline, passed here.
