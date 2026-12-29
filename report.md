# Cloud landing suite: land-cloud-union-after-as

## Setup warnings
none

- Branch: land-cloud-union-after-as, ac6414b "feature(minor): a result type after as may be a union, f(x) as int or text := …"
- First parent: 449507e; main: 449507e
- Areas asked: (none) — whole suite (no cloud-areas line). Areas run: whole suite, 502 tests. Samples ran.
- Baseline: e5305cb (2 hours ago) chore: wax full suite — 6539 ✓, 287 ✗ in 502 tests
- This run: wax tests: 6541 ✓, 285 ✗, 23 ⊘ skipped in 502 tests, 11279 s
- NEWLY FAILING: none
- NEW lines (test files not in baseline): none
- NEWLY PASSING: 2
  - ✗ a union result type with or, in a := definition
  - ✗ either_short(x) as int or text := if x > 0 then x else "neg"
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-14f6cf8221633cba, 7.8M)
- Setup: toolchain ok (hello 9 s); run: 188 min
- NOT RUN: none
