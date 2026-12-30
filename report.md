# Cloud landing suite: land-cloud-thirtieth-rules
## Setup warnings
none

Branch: land-cloud-thirtieth-rules 3e206c70 — test: verify-used-rules on the new main; first parent d4a3d845; main 1858f4ff
Areas asked: checker_proof law_runs theory_arithmetic theory_verify  (cloud-areas line)
Areas run: theory_verify theory_arithmetic checker_proof law_runs (plus hello); all four ran, result files present
Baseline: main test/results.txt 3813c600, 3 hours old (full suite, other state: 6663 ✓, 275 ✗)
This run: wax tests: 361 ✓, 16 ✗, 0 ⊘ skipped in 5 tests, 4165 s; failed: wax/test_theory_arithmetic.wax wax/test_theory_ver
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (build.tar.xz, 7.9M).
Setup 32 s; run 4165 s (~69 min; most waiting on lean/verify slots).

NEWLY FAILING (1, by name vs baseline):
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 182 unasked, 573 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"  (runner: regression, red and not in test/reds.txt; the extra certificates line is printed)
NEW lines: 0. NEWLY PASSING: 0 of these areas' names (the 4 areas' tests fail only in the 16 reds; the other 15 of 16 reds were red in baseline too).

All 16 red lines of this run:
✗ an index in its range keeps its predecessor in range, Proved: got "predecessor: Untested", expected "predecessor: Proved"
✗ a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 182 unasked, 573 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
✗ a broken law shows its counterexample: got "wrong_add: Untested", expected "wrong_add: FAILED, counterexample n = nat.successor(nat.zero)"
✗ a proof that uses an axiom is Proved and names what it rests on: got "fact: Axiom\ngiven: Axiom\nuses_given: Proved, rests on given", expected "fact: Axiom\ngiven: Axiom\nuses_given: Proved, rests on fact, given"
✗ a law whose two sides compute to the same is Proved without a proof: got "four: Untested", expected "four: Proved"
✗ a law the provers proved proves the laws after it: got "add_zero_right: Proved\ntwice_zero: /home/user/wax/data/wax-tests/1174/prover_used.wax line 2:53: nothing defines add_zero_right, neither as a function nor as a field of int: law twice_zero(m: nat): Equal(nat, m + 0 + 0, m) := add_zero_righ
✗ a law is proved by rewriting both sides with earlier laws that shrink them: got "/home/user/wax/data/wax-tests/1174/by_rewriting.wax line 1:110: refused by unknown name: nothing defines equal_congruent, neither the program nor the library: law multiply_one_left(n: nat): Equal(nat, 1 * n, n) := m
✗ laws `by` names that rewrite without end are refused: got "refused by proof", expected "refused by endless rewriting"
✗ a dividend is its truncated quotient times the divisor plus its remainder: got "rebuilt: /home/user/wax/data/wax-tests/1174/truncated_by.wax line 1:53: truncated_quotient is defined in floats, which this file does not use: add use \"/home/user/wax/wax/types/floats.wax\": theorem rebuilt(a: int, 
✗ the Euclidean remainder is below the divisor's distance from zero: got "under_divisor: refused by proof: by remainder_below: nothing defines remainder_below, neither the program nor the library; a by names a law the program or the library defines: check its spelling", expected "under_divisor: Pr
✗ assume a: p, then assume the opposite, proves p implies not not p: got "doubly_negated: /home/user/wax/data/wax-tests/1174/doubly_negated.wax line 1:36: -> writes a function type; a function value is written with =>: `(a, b) => a + b`: theorem doubly_negated(p: Prop): p implies not not p :=", ex
✗ a bool implies itself by the function giving its proof: got "bool_self_implies: /home/user/wax/data/wax-tests/1174/bool_self_implies.wax line 1:1: refused by value type: this gives function, the function says it gives (Case a (Arm yes a) (Arm no yes)): law bool_self_implies(a: bool): a implies a
✗ an implication in unicode proves a bound widened by one, as the named hypothesis does: got "widened, for every (Call in a ℕ): int, (Call in b ℕ): int: /home/user/wax/data/wax-tests/28680/widened.wax line 1:26: refused by argument type: no < takes (function, function); the nearest:\n  <(a: in
✗ a case's field may name the fields before it: got "/home/user/wax/data/wax-tests/28680/field_names_field.wax line 1:49: refused by unknown name: nothing defines n, neither the program nor the library: enum Some: Prop { witness(n: nat, e: Equal(nat, n + n, 4)): Some }", expected "s: Proved"
✗ a proof that two types are equal casts a value of one to the other: got "this list has no item at this place\nthis list has no item at this place\n/home/user/wax/data/wax-tests/28680/cast_kept.wax line 1:6: this calls cast (line 1 of cast_kept.wax), which wax refuses: cast(e: A == B, x: A): B :=
✗ a level may be one above a named level: got "/home/user/wax/data/wax-tests/28680/level_above.wax line 1:32: a universe's level is a whole number from 0, `max(u, v)` or a one-letter name: (Call + u 1) is none: raised(T: Type(u + 1)): Type(u + 1) := T", expected "Type(1)"
