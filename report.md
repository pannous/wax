INCOMPLETE: ratchet_census (not a test area: run.sh answered "no test of ratchet_census"; the other 9 areas ran)

# Landing suite: land-cloud-dotted-div

## Setup warnings
none

- Branch: land-cloud-dotted-div 8005fb61 "test: .÷ in a built compiler"; first parent ffebb072; main b51367d3
- Areas asked: hello element_wise operators broadcasting_wanted math julia_page script_wanted certificates ratchet_census self (from the cloud-areas line)
- Areas run: hello element_wise operators broadcasting_wanted math julia_page script_wanted certificates self (11 test files)
- Baseline: ae2a9c8a, 3 hours old (full suite 6715 ✓, 275 ✗ in 504 tests)
- This run: wax tests: 200 ✓, 3 ✗, 1 ⊘ skipped in 11 tests, 3042 s
- NEWLY FAILING: none (the 3 red lines, all in wax/test_operators_wanted.wax, are red in the baseline too):
  ✗ a parameter of kind type takes a type, as one of Type does: got "lower_type.wax line 2:7: no f takes (Type); the nearest:\n  f(a: type) as (a) -> a, line 1 of lower_type.wax\ndefine f(a: Type) to take them: print f(int)(3)", expected "3"
  ✗ a type named after a universe is that universe: got "universe_alias.wax line 1:13: this gives Type(1), the type name says it gives Type: type kind = Type", expected "3"
  ✗ format brackets the reading taken inside a call's brackets once: got "square(x: int) as int := x * x\nprint(((square of 3) + \"a\"))", expected "square(x: int): int := x * x\nprint((square of 3) + \"a\")"
- NEW lines: none
- NEWLY PASSING: none among the files that ran
- NOT RUN: ratchet_census (no such area; census is test/wax/ratchet_census.sh)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-ae4e461b9810c200, 8.0M)
- Setup: 35 s; run: ~51 min (certificates took most of it)
