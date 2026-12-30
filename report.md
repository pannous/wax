# Cloud landing suite: land-cloud-new-seed-1230

## Setup warnings
none

INCOMPLETE: native (test_native.sh not run: "nothing under wax/extensions/native … changed since origin/main")

- Branch: land-cloud-new-seed-1230 ebf1716d "test: the certificates of the new seed"; first parent 0e0eba41; main 0e0eba41
- Areas asked: certificates law_runs native proof_refusals_wanted proposition_refusals_wanted theory_arithmetic theory_verify (cloud-areas line, not whole suite)
- Areas run: all but native (plus theory_verify_wanted pulled in)
- Baseline: 82260a30, 2 hours old (6620 ✓, 281 ✗ in 502 tests); this run: 397 ✓, 25 ✗ in 7 tests, 3194 s
- NEWLY FAILING (2, both only because the certificates summary line now precedes the verdict):
  ✗ wax verify: a law over nat is proved by induction
  ✗ wax verify: a law with its proof is Proved
  got "certificates: 571 hit, 71 unasked, 0 kernel changed, 0 axiom gone, 0 type changed, 2 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
  got "certificates: 608 hit, 112 unasked, ... 2 value changed ...\ndoubled: Proved", expected "doubled: Proved"
- NEW lines (test file not in baseline): none
- Newly passing: not computed (areas run; baseline holds other files)
- Remaining 23 red lines were red in baseline too.
- Native wax built: yes (tree's wax1-03d8c126cf2c962c); compiler packed: yes (7.9M)
- Setup: about 350 s incl. hello; run 53 min
