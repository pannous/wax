# Cloud landing suite: land-cloud-result-union-type

## Setup warnings
none

- Branch: land-cloud-result-union-type, ac6414b, "feature(minor): a result type after as may be a union, f(x) as int or text := …"
- First parent: 449507e; main: 449507e. (The branch was deleted from origin after the claim, so the parent could not be deepened; it is in the clone.)
- Areas asked: none (no cloud-areas line); Areas run: whole suite (502 tests)
- Baseline: e5305cb (2 hours ago), wax tests: 6539 ✓, 287 ✗, 23 ⊘ skipped in 502 tests, 1
- This run: wax tests: 6541 ✓, 285 ✗, 23 ⊘ skipped in 502 tests, 1
- NEWLY FAILING: none
- NEW (file not in baseline): none
- NEWLY PASSING: 2
  - ✗ a union result type with or, in a := definition
  - ✗ either_short(x) as int or text := if x > 0 then x else "neg"
- Native wax built: yes (hello green); compiler packed: yes (7.8M)
- Setup 34 s; run 193 min (11602 s)
