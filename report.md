# Cloud landing suite: land-cloud-list-of-class

## Setup warnings
none

- Branch: land-cloud-list-of-class, cd1b2ff, "fix: as list<T> converts each item as x as T converts one value, parse(reply) as list<Quake>"
- First parent: 67aa4c4; origin/main: 67aa4c4
- Areas asked: none (no cloud-areas line); Areas run: whole suite (498 tests, samples present)
- Baseline: main test/results.txt 28cd9d7, 2 hours old: `wax tests: 6249 ✓, 311 ✗, 23 ⊘ skipped in 497 tests`
- This run: `wax tests: 6280 ✓, 313 ✗, 23 ⊘ skipped in 498 tests, 10792 s`
- Native wax built: yes (hello green, 9 s); compiler packed: yes (/tmp/build.tar.xz, 5.7M)
- Setup 33 s; run ~180 min (test_certificates hung ~40 min on blocked network, test_samples ~30 min)

## NEWLY FAILING (4)
- ✗ a list of anys as a list of floats takes the ints they hold as floats, and no text: got [[1, 2.5], [1, 7]], expected [[1, 2.5], []]
- ✗ an any holding a list is converted to a list of ints: got [[1, 2], [1, 2], [1, 7]], expected [[1, 2], [1, 2], [-1]]
  (both look like the branch's as list<T> change: items that don't convert are no longer refused/dropped)
- ✗ samples/wasm/wasm_interop.wax compiles: line 40:1: this value's type is not settled yet where a function without a written result type takes it: write its type, `xs: list<int> = []`: class Calculator {
- ✗ samples/wasm/wasm_interop.wax prints its kept text: same compile error (status 1)

## NEW lines (test files absent from baseline)
none listed separately (498 vs 497 tests; no new-only failing lines)

## NEWLY PASSING (2)
- ✗ a parameter that stays meets a result that is a function
- ✗ wax --sandbox refuses a process
