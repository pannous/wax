# Cloud landing suite: land-cloud-joined-thirteen

## Setup warnings
none

- Branch: land-cloud-joined-thirteen, 5aa31c4 "the batch of ten and the next three: library-word-of-nat, own-function-passed-over, mutual-functions-law"
- First parent: d5df6f6. main: 88a97ba.
- Areas: whole suite (the commit has no `cloud-areas:` line). Areas asked: none. Areas run: all 497 tests. NOT RUN: none. Samples folder present.
- Baseline: main test/results.txt, commit 46de255, 12 minutes old at fetch time.
  - Baseline: `wax tests: 6153 ✓, 319 ✗, 22 ⊘ skipped in 493 tests, 9283 s`
  - This run: `wax tests: 6227 ✓, 320 ✗, 22 ⊘ skipped in 497 tests, 7757 s`
- Native wax built: yes (the tree's wax1 compiler built from the seed). Hello was green: 13 ✓. Compiler packed: yes, 5.6M.
- Setup: 26 s. Run: about 129 min.

## NEWLY FAILING (8, by name; the first 300 characters of each line are in the first seven below)
These are all `wax verify` / proof tests. They are in wax/test_proof_refusals_wanted.wax, wax/test_proposition_refusals_wanted.wax, wax/test_theory_arithmetic.wax and the verify test.
- ✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 0 hit, 129 unasked, 503 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question
- ✗ wax verify: a law with its proof is Proved: got "certificates: 0 hit, 171 unasked, 510 kernel changed, ...\ndouble_even: Proved", expected "double_even: Proved"
- ✗ wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 210 unasked, 672 kernel changed, ...\ntested: Tested", expected "tested: Tested"
- ✗ wax verify: a broken law shows its counterexample: got "certificates: ...\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
- ✗ wax verify: an unproven law shows as Unproven: got "certificates: ... \nhard: Unproven", expected "hard: Unproven"
- ✗ wax verify: a law over nat is proved by induction: got "certificates: ...\ndoubled: Proved", expected "doubled: Proved"
- ✗ a bound no hypothesis gives is not Proved (wax/test_theory_arithmetic.wax)
- ✗ refl proves what computes to the same (wax/test_proposition_refusals_wanted.wax)

The `wax verify` ones come from a "certificates: 0 hit, N unasked, M kernel changed ..." line printed before the verdict, with no certificate hit. The line did not appear in the baseline's expected output. It looks like the run's fresh certificates are stale against this tree's kernel. They may be a cache effect of a new build rather than a real regression.
Also red: "wax verify: a law with its proof is Proved" in wax/test_proof_refusals_wanted.wax, with a second `wax verify` message about `double_even` from line 9:24.

NEW lines (test files the baseline lacks): 0 by file. 4 more red tests are in the cloud run but not the baseline: the first is `wax/test_records.wax` (red in the baseline too, so it is not new).

## NEWLY PASSING: 7
- as! forces a value by the wanted type's lossy rule: an int wraps into a byte
- as! wraps 2^63 into an i64
- as! wraps an int into an i32: 2^31
- as! wraps an int into an i32: 2^40
- fields run together are refused, the fix separating them
- match mx { 1: 'one' _: 'many' }
- switch sx { 1: 'one' 2: 'two' default: 'many' }

Failed files also differ: test_conversion_wanted.wax and wax/test_records.wax are no longer failing; wax/test_native.sh is newly failing.
