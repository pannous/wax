# Cloud landing suite: land-cloud-smaller-calls 6684b5e

## Setup warnings
none

- Branch: land-cloud-smaller-calls, 6684b5e "test: the laws of a recursion in the cloud"; first parent 1ec95ec; origin/main 33cb2a0
- Areas asked: certificates functions_calls law_runs laws_page laws_wanted native rules subtype_laws theory theory_arithmetic theory_connectives theory_effects theory_elaborate theory_induction theory_logic theory_measures theory_nested theory_overloads theory_prelude_checked theory_prelude_numbers theory_proof_steps theory_statements theory_subtypes theory_untyped theory_values theory_verify time_cap typed_rules 
- Areas run: all 28 asked areas ran (39 test files, each with a result file); none missing
- Baseline: a0a1b51 (53 min old at fetch) full suite 5570 ✓, 455 ✗ in 477 tests (compared by name; baseline's per-file lines not separable, so the newly-passing count is not meaningful for an areas run)
- This run: wax tests: 851 ✓, 134 ✗, 0 skipped in 39 tests, 4470 s
- NEWLY FAILING (5, by test name):
  ✗ a law that raises at a value shows the value: got "falls: FAILED, counterexample number = 0\n/home/user/wax/data/wax-tests/5221/fibonacci_before.wax line 2:25: it >= 0 is checked when the program runs: law falls(number: nat): fibonacci(number - 1) > 0", expected "falls: FAILED, counterexample nu
  ✗ a return in a while over nat is the function's value: got "error while executing at wasm backtrace:\n    0:  0x681d6 - <unknown>!apply(function: Term, argument: Term) → Term\n    1:  0x69125 - <unknown>!placed_all(t: Term, depth: int, values: list<Term>) → Term\n    2:  0x69119 - <unknown>!p
  ✗ an append of two vectors is a vector of the two lengths' sum: got "this list has no item at this place\nthis list has no item at this place\nthe kernel instantiates with closed values only, one of these has a loose variable", expected ""
  ✗ every law program has the verdicts of a search whether it reads the certificates its own first run wrote: got 1, expected 0
  ✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: /home/user/wax/data/wax-tests/wax1-d5e629b8f72ad73f/bin/wax --heap-mb 16 /home/user/wax/data/wax-tests/certificates.4381/limited/wax-seed/ve
- NEW lines (test file absent from baseline): none identified
- Newly passing: not computed per file (areas run)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-d5e629b8f72ad73f, 4.5M)
- Setup: ~29 s; hello 8 s; run: 4470 s = ~74.5 min
- Note: 134 red are mostly theory/*_wanted tests also red in baseline; test_certificates.sh was killed at its 3600 s cap.
