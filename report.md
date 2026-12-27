# Cloud landing suite: land-cloud-ill-typed-axiom-areas

INCOMPLETE: theory proof verify check enum direct_run_proof_steps theory_verify (no test of these areas: run.sh answers "no test of verify" and exits 2; only rules, certificates, types ran)

## Setup warnings
none

- Branch: land-cloud-ill-typed-axiom-areas, 0db24cb, "test: areas of ill-typed-axiom on main"; first parent f3024c6; main f386dc2
- Areas asked: theory rules certificates proof verify check enum types direct_run_proof_steps theory_verify (from the commit's cloud-areas line)
- Areas run: rules certificates types (7 tests)
- Baseline: main test/results.txt 28cd9d7, 3 hours old: 6249 ✓, 311 ✗ in 497 tests
- This run: wax tests: 170 ✓, 2 ✗, 0 skipped in 7 tests, 3735 s; failed: wax/test_certificates.sh
- Hello: green (13 ✓). Native wax built. Compiler packed (wax1-8f81f244925aa916, 5.7M).
- Setup 41 s; run about 62 min.

## NEWLY FAILING (baseline holds test_certificates.sh all green)
- ✗ test_certificates.sh exited 137
- ✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: wax-seed/verify.wasm --stage-costs ...
  (the earlier asserts of the script, e.g. "a program with laws is not certified until wax verify certifies it", passed; the final step ran past the cap)

## NEW lines: 0. NEWLY PASSING: 0.
## NOT RUN: the 7 areas above have no test files.
