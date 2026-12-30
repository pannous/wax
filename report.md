# Landing suite: land-cloud-grammar-typed-once

## Setup warnings
none

Branch: land-cloud-grammar-typed-once a3a7b904 "perf: a file's reading in its own grammar gives that grammar, so the compiler types 1206 of its functions once, not twice"; first parent 0e0eba41; main 0e0eba41.
Areas asked: hello rules library packages modules reflection proof_page samples native (from cloud-areas line)
Areas run: 14 tests ran (native skipped by run.sh: nothing under native/emit/format changed)
Baseline: 82260a30 (4 hours old). Baseline summary is the whole suite: 6620 ✓, 281 ✗ in 502 tests (not comparable in totals).
This run: wax tests: 451 ✓, 2 ✗, 3 ⊘ skipped in 14 tests, 2160 s; failed: test_reflection_wanted.wax wax/test_modules.wax
Reds:
- ✗ f.name: got line 26:18: nothing defines name, neither as a function nor as a field of function: check("f.name", f.name, "gcd"), expected it compiles
- ✗ a compiled module and the program using it share the values of a file both use: got "0", expected "2"
NEWLY FAILING (by test name vs baseline): none (both reds are in the baseline).
NEW lines: 0. Newly passing: not determined (baseline holds other files' reds).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-d53e24de4780965a). Setup: 34 s shown for the last step, run 36 min.
