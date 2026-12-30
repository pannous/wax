INCOMPLETE: quantities
# Cloud landing suite: land-cloud-thirtythird-parameters

## Setup warnings
none

- Branch: land-cloud-thirtythird-parameters, 806763f, "test: new-type-parameters on the stack of 30 Dec"; first parent de8ff41; origin/main 42cd8a8
- Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: subtype alias functions_calls functions samples rules numbers units quantities class records conversion color theory theory_verify language_proof checker_proof
- Areas run: all of them but `quantities`. NOT RUN: quantities (no test of that name exists: run.sh said "no test of quantities", so I ran the rest). The report's first line is therefore INCOMPLETE: quantities.
- Baseline: 8e783c6 (38 minutes old at the start of the comparison) full suite 6697 ✓, 284 ✗ in 504 tests
- This run: wax tests: 1547 ✓, 121 ✗, 3 ⊘ skipped in 61 tests, 7766 s (baseline: 6697 ✓, 284 ✗ in 504 tests)
- NEWLY FAILING by check name against the baseline: none (0)
- run.sh's own regression line, red and not in test/reds.txt: `wax/test_theory_arithmetic.wax: a bound no hypothesis gives is not Proved`: got "certificates: 0 hit, 108 unasked, 647 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0". The baseline holds a red of the same name, so the name comparison does not show it; the got text has an extra certificates line.
- NEW lines (test file absent from the baseline): none found
- NEWLY PASSING (names red in the baseline, green here): 3: a position proved in range from the loop's bounds leaves no check; a universe never holds itself; levels do not include each other
- Samples: present; test_samples.sh ran (3 ✓, 1 ⊘ skipped: kick.wav needs SDL3)
- Native wax built: hello was green with the tree's compiler; no build.log errors
- Compiler packed: yes (wax1-3e9e861a29de28eb, 7.7M)
- Setup: 36 s; run: about 129 min (test_checker_proof.sh took 4291 s)
