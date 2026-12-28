INCOMPLETE: enum functions overloading function_values_page direct_run_proof_steps (no test file test/test_<area>.wax or test/wax/test_<area>.sh exists for them; run.sh refuses the whole call with "no test of function_values_page", so the other 13 areas were run on their own)

# Landing suite: land-cloud-capital-constant-type

## Setup warnings
none

- Branch: land-cloud-capital-constant-type bbee76f "test: trial of the capital constants and bare optionals"; first parent 0107fc2; main 581bf9b
- Areas: from the commit's cloud-areas line
- Areas asked: hello types enum enum_wanted enum_page optional_page optional_wanted constant_page constant_wanted variable_page functions overloading matching rules function_values_page lambda_page samples direct_run_proof_steps
- Areas run: hello types enum_wanted enum_page optional_page optional_wanted constant_page constant_wanted variable_page matching rules lambda_page samples (hello alone: 13 ✓)
- Baseline: d15daec, 2 hours old; full suite 6429 ✓, 288 ✗ (not comparable in size)
- This run: wax tests: 343 ✓, 8 ✗, 3 ⊘ skipped in 20 tests, 2327 s
- Native wax built: yes (hello green). Compiler packed: yes (wax1-73260d32c161d3a0, 7.2M)
- Setup 46 s; run about 39 min

## NEWLY FAILING (in this run, not in baseline; run.txt calls them regressions not in test/reds.txt)
- wax/test_types.wax: a block gives a list? : got "no present takes (list?); the nearest: present(x: T?) ..." 
- wax/test_types.wax: a function takes a constant of one letter : got "hint: ... the parameter counts read it as print(even(N)): print even N\nyes", expected "yes"
- wax/test_types.wax: a letter nothing names is a type still, beside a constant : same hint printed, expected "yes\n1"
- wax/test_types.wax: a list? takes lists of any items and ø : got wasm validation "type mismatch: expected (ref null $type), found (ref null $type)", expected "2\n1\n0"
- wax/test_types.wax: a list? with a default may be left out : same wasm type mismatch, expected "0\n1"
- wax/test_types.wax: a map? takes a map and ø : same wasm type mismatch, expected "1\n0"

## Also red, same as baseline (test_optional_wanted)
- a plain result type that can answer ø is read as optional, with a warning: got "this gives ø, the function says it gives int: ()", expected it compiles
- def half(x: int) as int { if x < 0 { return ø }; x / 2 }: same

NEW lines (test file not in baseline): 0. Newly passing: not computed (baseline holds the whole suite).
