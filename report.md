# Cloud landing suite: land-cloud-bang-at-item

## Setup warnings
none

Branch land-cloud-bang-at-item, ce193d4, "fix: a method called with ! changes an item of a list or an entry of a map in place, m["k"].sort!". First parent 337c3c7, main 46de255. Areas: whole suite (no cloud-areas line).
Areas asked: (none, whole suite). Areas run: whole suite, 497 tests.
Baseline: 505f0d9 (55 minutes old, hourly full suite at 145ae3f): `wax tests: 6220 ✓, 320 ✗, 22 ⊘ skipped in 497 tests, 7187 s`
This run: `wax tests: 6229 ✓, 313 ✗, 22 ⊘ skipped in 497 tests, 10494 s`

NEWLY FAILING (1, verbatim): ✗ a part of a value written with a type is never given a value as if it were a name  (test_theory_statements_wanted.wax; run.sh lists it as a red not in test/reds.txt)
Also listed by run.sh as a regression: test_guardrails.wax "boxed-any" — red in the baseline too (same text), so not new by name.
NEW lines (test file not in baseline): none found.
NEWLY PASSING: 8, all verify-related: a bound no hypothesis gives is not Proved; refl proves what computes to the same; wax verify gives each axiom and law its verdict, from any folder; wax verify: a broken law shows its counterexample; …a law nobody proved is Tested; …a law over nat is proved by induction; …a law with its proof is Proved; …an unproven law shows as Unproven.
NOT RUN: none (every result file has ✓/✗ lines). Samples folder present; test_samples.sh ran.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-be1d8e6c, 5.7M).
Setup: 40 s. Run: ~175 min (slow; one test killed by the guard).
