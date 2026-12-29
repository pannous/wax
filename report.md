# Landing suite: land-cloud-twentyfirst-roots

## Setup warnings
none

Branch: land-cloud-twentyfirst-roots 2d116146 "test: exact roots on the second batch"; first parent 31a3e524; main 1d97c87d.
Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: certificates check color conversion direct_run_proof_steps draw dynamic exact geometry graphics hyperreal law_runs laws_page math modules native number_page numbers operators reals roots samples subtype theory_arithmetic theory_verify unicode 
Areas run: 44 test files ran, ALL asked areas; note: INCOMPLETE not determined per-area beyond that count (44 files).
Baseline: 48c3c597 (2 hours old): 6620 ✓, 281 ✗ in 502 tests (whole suite).
This run: 1515 ✓, 29 ✗, 7 skipped in 44 tests, 4384 s.

NEWLY FAILING (4, all also listed by the run as regressions not in test/reds.txt):
- ✗ wax/test_theory_arithmetic.wax: a bound no hypothesis gives is not Proved
- ✗ wax/test_certificates.sh: a proof by a module's axioms turns no certificate down in the next run
- ✗ wax/test_certificates.sh: a second wax verify of a law found by searching turns no certificate down
- ✗ wax/test_native.sh: wax verify gives each axiom and law its verdict, from any folder
(got/expected text not captured by the name comparison; see results.txt)

NEW lines (test file absent in baseline): not separately computed.
Newly passing: the "254" by name comparison counts baseline reds of test files that did not run, so it is unreliable; fixed per run.txt: test_subtype_wanted.wax "the type of i names the argument before it".
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-e5a93955d74f690a, 7.9M).
Setup ~ part of 4741 s total; run 73 min.
