# Cloud landing suite: land-cloud-equation-step-refused-b

## Setup warnings
none

- Branch: land-cloud-equation-step-refused-b, ebe96cc2, "chore: areas for the cloud"; first parent f87351a3; origin/main 33d6f79f
- Areas: from the commit's cloud-areas line (54 areas). Areas asked: 54; areas run: all 54 (55 result files incl. hello); none missing, NOT RUN: none
- Baseline: de771e88, 85 minutes old (full suite 6762 ✓, 276 ✗, 22 ⊘ in 504 tests)
- This run: wax tests: 1253 ✓, 128 ✗, 3 ⊘ skipped in 59 tests, 10452 s
- NEWLY FAILING (1, regressions red and not in test/reds.txt):
  - ✗ wax/test_check.wax: a proof of a name's value is refused once the name holds another, the refusal naming the name
- NEW lines (file absent in baseline): none found
- Newly passing: 147 by raw comparison, but the baseline holds the full suite, so most are tests outside this areas run, not a fix; run.txt lists 1 fixed-green: wax/test_theory_logic.wax: Exists eliminates into Prop only: its witness stays inside proofs
- Other reds (~127) are in the baseline's red set (theory/_wanted files) and listed in the summary line of /tmp/run.txt
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (9.2M)
- Setup 34 s; hello ~9 min; run about 175 min (10452 s)
