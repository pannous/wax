INCOMPLETE: native
# Cloud landing suite: land-cloud-release-prepared-modules

## Setup warnings
none

- Branch: land-cloud-release-prepared-modules, b5046fbd, "fix: a program's own code is not kept prepared beside the compiler, only the modules it uses"
- First parent: 22027062; origin/main: 7d871670
- Areas: from the commit's `cloud-areas:` line: native use modules
- Areas asked: native use modules
- Areas run: use, modules (4 test files); `native` was not run: test_native.sh was skipped by the runner ("nothing under wax/extensions/native ... changed since origin/main") -> NOT RUN: test_native.sh
- INCOMPLETE: native (skipped by the runner's change filter)
- Baseline: ae2a9c8a, 85 minutes old: 6715 ✓, 275 ✗ in 504 tests
- This run: 131 ✓, 1 ✗ in 4 tests, 285 s; failed: wax/test_modules.wax
- Newly failing: none. The one red line, "a compiled module and the program using it share the values of a file both use: got "0", expected "2"", is also red in the baseline.
- NEW lines: none. Newly passing: 0.
- Native wax built: yes (hello green, 13 ✓, 7 s)
- Compiler packed: yes (wax1-30ebbd942e911532, 7.9M)
- Run: about 5 minutes
