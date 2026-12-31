# Cloud landing suite: land-cloud-logic-with-markup

## Setup warnings
none

- Branch: land-cloud-logic-with-markup, b882e590 "chore: areas for the cloud"; first parent 3309619d; main 26b53cf7
- Areas: from the commit's `cloud-areas:` line (47 areas). Areas asked: 47 (/tmp/asked.txt); areas run: all 47, every one has a result file. NOT RUN: none.
- Baseline: d9f45f19 (2 hours old) "wax full suite 6822 ✓, 272 ✗, 23 ⊘ in 505 tests"
- This run: wax tests: 1208 ✓, 130 ✗, 3 ⊘ skipped in 48 tests, 3058 s
- NEWLY FAILING (by test name vs. the baseline): 0
- NEW lines (test file not in the baseline): none found
- Newly passing: 141 by name against the whole-suite baseline, which counts baseline reds from files this areas run did not run, so the number is inflated and not used as a verdict. Not restricted per file.
- The failing files are all theory*, proof_wanted, markup_wanted and proof_refusals_wanted; every one of the 129 distinct red names is also red in the baseline.
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-3249811c1fe96297, 8.0 MB).
- Samples folder present; samples ran (3 skipped: SDL3 needed).
- Setup + run: about 56 minutes (setup/hello ~7 min, run 3058 s).
