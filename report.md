# Cloud landing suite: land-cloud-own-function-passed-over-5

## Setup warnings
none

- Branch: land-cloud-own-function-passed-over-5, a42dda8, "feature(minor): a call that passes over a nearer function for the library's says so, naming both"
- First parent: 6af6ade; main: 12f98e3
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: apps enum_page errors exact fractions functions functions_calls hello library modules money overloading raise samples theory_elaborate theory_subtypes variants 
- Areas run: all asked areas have result files (file names differ from area names, e.g. functions_calls, library as test_library.sh, samples as test_samples.sh)
- Baseline: 6e73e9a 34 minutes ago (full suite 6144 ✓, 320 ✗)
- This run: wax tests: 908 ✓, 62 ✗, 3 ⊘ skipped in 30 tests, 2074 s
- Failed files: test_errors_wanted, test_functions_wanted, test_modules, test_overloading_wanted, test_theory_elaborate(+_wanted), test_theory_subtypes(+_wanted)
- A "Killed" line appeared in the run output (guarded cap on one test); test_samples.sh shows 4 ✓, 0 ✗.

## NEWLY FAILING (1)
✗ a law computes through functions calling each other, reached through a third
Full line: ✗ a law computes through functions calling each other, reached through a third: got "a: mutual_third.wax line 4:1: the kernel refuses what typing made of this function: refused by value type: a is declared a third(·Subset.intro(int, int, 1, Equal.refl[1](bool, bool.yes))) == bool.yes, its value E

## NEW lines (test file not in baseline): none identified
## Newly passing: not reliably computed (baseline holds the whole suite, this run only 30 tests; raw count 257 is inflated by unrun files)
- Native wax built: yes (hello green in 7 s, compiler wax1-cd5f27e7a65044af)
- Compiler packed: yes (5.3M)
- Setup: 33 s; run: about 35 min
