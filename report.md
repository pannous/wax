# Landing suite: land-cloud-stack-tip-1231g
## Setup warnings
none

- Branch: land-cloud-stack-tip-1231g e9450989 fix: a stored list or map that starts empty, and a stored instance, are read back as their type
- First parent: 7ae3be6e (its fetch failed locally; read from the earlier rev-parse); main: 33b82a72
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all.
- Baseline: d9f45f19, 69 minutes old at the check; wax tests: 6822 ✓, 272 ✗, 23 ⊘ skipped in 505 tests, 9736 s; failed: test_R_wanted.wax test_agnostic_wanted.wax te
- This run: wax tests: 6853 ✓, 276 ✗, 23 ⊘ skipped in 507 tests, 12846 s; failed: test_R_wanted.wax test_agnostic_wanted.wax t
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (wax1-623acdacb778690a, 8.0M)
- Setup 34 s; run 12846 s (214 min)

## NEWLY FAILING (4)
- ✗ a proposition with a witness stands beside a page's markup (test_direct_run_proof_steps): got "…types.wasm/system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it…"
- ✗ an enum whose case holds a proof of not p compiles (test_effects): got "…system.wax line 235:35: a proof has no value when the program runs: nothing shows or compares it…"
- ✗ an enum's parameter p is its own, not the p of a library (test_direct_run_proof_steps): same system.wax line 235:35 error
- ✗ the console keeps an enum (test_native.sh): got green

NEW lines (files absent from baseline): none checked beyond name comparison; 0 newly passing.
NOT RUN: none. Samples folder present.
