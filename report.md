# Cloud landing suite: land-cloud-seventeenth-hint

## Setup warnings
none

- Branch: land-cloud-seventeenth-hint, 2d71c78, "test: the hint for a value nothing uses"
- First parent: a0f4e56; main: 4fad639
- Areas: from the commit's `cloud-areas:` line (16 areas: effects cli frames functions modules native operators raise samples theory_verify traits types laws_page dynamic direct_run_proof_steps check)
- Areas asked: those 16. Areas run: all 16 (35 test files, each with a result file). Samples folder present, test_samples.sh ran.
- Baseline: 4fad639, 74 minutes old: `wax tests: 6597 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 11802 s`
- This run: `wax tests: 1401 ✓, 41 ✗, 6 ⊘ skipped in 35 tests, 3468 s`
- NEWLY FAILING (1, matches the run's own "regressions, red and not in test/reds.txt"):
  - ✗ wax verify gives each axiom and law its verdict, from any folder (wax/test_native.sh): got "certificates: 0 hit, 116 unasked, 520 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question…"
- NEW lines (file absent from baseline): 0
- Newly passing: 5 (this run's green tests that the baseline lists red):
  - a dividend is its Euclidean quotient times the divisor plus its remainder
  - a theorem is proved by the law its `by` names
  - a theorem is proved by the laws `by` names in parentheses
  - a theorem is proved by the laws its `by` names, one after the other
  - the Euclidean remainder is never negative
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-cc63b641f66b1dcf, 7.9M)
- Setup: 46 s; run: 58 min (3468 s)
