# Landing suite: land-cloud-library-word-of-nat-3

## Setup warnings
none

Branch: land-cloud-library-word-of-nat-3 @ 066bfc6 "fix: a module's fraction(n, d) keeps its calls beside the library's, whose denominator has a condition"
First parent: a608924. main: e601a58.
Areas: cloud-areas line present (not whole suite).
Areas asked: hello fractions money enum_page library samples apps functions modules overloading theory_elaborate theory_subtypes exact
Areas run: all asked (23 tests; samples ran, test_samples.sh result present)
Baseline: bc48b51 (2 hours ago) 6114 ✓, 333 ✗, 20 ⊘ in 490 tests (whole suite)
This run: 719 ✓, 61 ✗, 3 ⊘ skipped in 23 tests, 2038 s
Failed files: test_enum_page, test_functions_wanted, wax/test_modules, wax/test_overloading_wanted, wax/test_theory_elaborate(+_wanted), wax/test_theory_subtypes(+_wanted)

## NEWLY FAILING (2)
- ✗ test_enum_page.wax compiled and ran  (also reported by the run as a regression: red and not in test/reds.txt)
- ✗ a law computes through functions calling each other, reached through a third: got "a: .../mutual_third.wax line 4:1: the kernel refuses what typing made of this function: refused by value type: a is declared a third(·Subset.intro(int, int, 1, Equal.refl[1](bool, ..." (cut at 300 chars)

NEW lines (file not in baseline): none found.
Newly passing: not computed reliably (baseline is the whole suite; only 23 files ran).
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-25d49cc13fdc7a16, 5.3M).
Setup: ~29 s. Run: ~34 min.
