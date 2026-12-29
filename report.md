# Cloud landing suite: land-cloud-return-empty

## Setup warnings
none

- Branch: land-cloud-return-empty @ 1c2ddf8 "a function that may give ø is refused with its line and the type to declare"; first parent 53c66e4; main 53c66e4
- Areas asked: (none) — whole suite. Areas run: whole suite (502 tests)
- Baseline: c3c3cc1 (47 minutes old at fetch) full suite 6568 ✓, 287 ✗ in 502 tests
- This run: wax tests: 6591 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 11809 s
- NEWLY FAILING: 0
- NEW (file not in baseline): 0
- NEWLY PASSING: 6
  - ✗ a function that gives nothing is no map's, at the user's line
  - ✗ a union result type with or, in a := definition
  - ✗ an error in the debug build mode names its file and line
  - ✗ def read_global(): global squared_global; squared_global*squared_global
  - ✗ either_short(x) as int or text := if x > 0 then x else "neg"
  - ✗ global reads the variable as it is when called
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-6730b7c625fada25, 7.8M)
- Run: ~197 min
