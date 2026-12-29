# Cloud landing suite: land-cloud-head-as-reader

## Setup warnings
none

- Branch: land-cloud-head-as-reader, ddb6655 "wip: a definition's as is read as the colon before its type, in one place for functions, methods and variables"
- First parent: not available (clone is shallow; `git rev-parse HEAD^1` failed even after --deepen=1). origin/main: 5d5661b
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all.
- Baseline: 7293cbc, 3 hours old: 6429 ✓, 288 ✗ in 501 tests
- This run: 6351 ✓, 289 ✗, 23 skipped in 501 tests, 12286 s (about 205 min; test_certificates and test_checker_proof ran very long under the guards)
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (/tmp/build.tar.xz, 7.3M)
- Setup: 38 s. Samples folder present.

## NEWLY FAILING (3)
✗ public and global before a definition change nothing: got "modifiers.wax line 2:1: wax does not lower this form: global twice(t: text) as text := t * 2", expected "a.a."
✗ test_functions_page.wax compiled and ran
✗ test_operator_page.wax compiled and ran

NEW lines (test file absent from baseline): none found
## NEWLY PASSING (2)
✗ a union result type with or, in a := definition
✗ either_short(x) as int or text := if x > 0 then x else "neg"
