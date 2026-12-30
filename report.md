# Cloud landing suite: land-cloud-thirtyseventh-final

## Setup warnings
none

- Branch: land-cloud-thirtyseventh-final, 5b80778, "test: the final stack, areas an earlier run left out"; first parent 26442ba; main 8e783c6
- Areas: cloud-areas line present. Areas asked: alias class enum functions hello i18n operators records subtype theory types. Areas run: the same (all 11).
- Baseline: e135642 (48 seconds old at comparison), 6709 ✓, 273 ✗ in 504 tests (full suite)
- This run: 1489 ✓, 124 ✗, 0 skipped in 59 tests, 3204 s (~53 min)
- NEWLY FAILING (1): `✗ a bound no hypothesis gives is not Proved` (wax/test_theory_arithmetic.wax; the run also lists it as a regression, red and not in test/reds.txt)
- NEW lines (file not in baseline): none seen
- Newly passing: not computed per file (the baseline covers the whole suite, so a count would include tests outside the areas run)
- Native wax built: yes (hello green, 13 ✓ in 14 s)
- Compiler packed: yes, wax1-b859d426d0b2f2af, build.tar.xz 7.7M
- Setup: 55 s
