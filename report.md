# Cloud landing suite: land-cloud-case-passed-by-name

## Setup warnings
none

- Branch: land-cloud-case-passed-by-name, 5177427, "test: case-passed-by-name in the cloud"
- First parent: not fetched (deepen failed: "Needed a single revision"); main: ef27dbc
- Areas: from the commit's cloud-areas line (26 areas). Areas asked = areas run; no NOT RUN.
- Baseline: e135642 (3 hours ago, full suite).
- This run: wax tests: 1170 ✓, 116 ✗, 3 ⊘ skipped in 48 tests, 3962 s; failed: test_functions_wanted.wax wax/test_mo
- Baseline: wax tests: 6709 ✓, 273 ✗, 23 ⊘ in 504 tests
- NEWLY FAILING (1): ✗ a bound no hypothesis gives is not Proved  (wax/test_theory_arithmetic.wax; the run's own list also flags it as a regression: red and not in test/reds.txt)
- NEW lines (test file absent from baseline): none found
- Newly passing: 156 by name, but the baseline covers the whole suite, so this count mostly reflects tests not run here. Fixed per run.txt: wax/test_theory_logic.wax "Exists eliminates into Prop only: its witness stays inside proofs"
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-a812a4220ad5e531, 7.7M)
- Setup: 44 s; run: about 66 min
