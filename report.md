# Cloud landing suite: land-cloud-values-stack

## Setup warnings
none

Branch: land-cloud-values-stack 6275776 — chore: cloud run of law-reading and value-in-a-type behind the others
First parent: b555e00; main: eb364f8
Areas: cloud-areas line (53 tests ran)
Areas asked: check checker_proof direct_run_proof_steps dynamic enum_page functions_calls hello law_runs laws_page proof_page proof_refusals_wanted proof_wanted raise rules samples self subtype_laws subtype_page theory theory_connectives theory_elaborate theory_induction theory_logic theory_proof_steps theory_statements theory_subtypes theory_values theory_verify types types_own 
Areas run: all asked (53 tests)
Baseline: eb364f8 (17 min old): wax tests: 6342 ✓, 302 ✗, 23 ⊘ skipped in 500 tests, 1
This run: wax tests: 1245 ✓, 137 ✗, 4 ⊘ skipped in 53 tests, 5434 s; failed: test_proof_wanted

Compared by test NAME only (baseline lines carry no file prefix; baseline at a different commit, not restricted to ran files, so NEWLY PASSING not computed). 137 red lines in this run, 300 in baseline; 19 names not in the baseline:

wax/test_theory_recursors_wanted.wax: Even and Odd name each other: one block, each recursor taking both motives: got "even_odd.wax line 2:68: refused by unknown name: nothing defines n, neither the program nor the library: enum Even: nat -> Prop { zero: Even(nat.zero), step(n: nat, h: Odd(n)): Even
wax/test_theory_logic.wax: Exists eliminates into Prop only: its witness stays inside proofs: got "", expected "refused by argument type"
wax/test_theory_arithmetic.wax: a bound no hypothesis gives is not Proved: got "certificates: 0 hit, 160 unasked, 592 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b
wax/test_theory_logic.wax: a recursor's computing is refl's to prove: a wrong value is refused: got "refused by unknown name", expected "refused by value type"
wax/test_theory_overloads.wax: an operator declared for two types is chosen by the values given: a list: got "function", expected "list<nat> -> list<nat>"
wax/test_theory_verify.wax: assume a: p, then assume the opposite, proves p implies not not p: got "doubly_negated: doubly_negated.wax line 1:36: -> writes a function type; a function value is written with =>: `(a, b) => a + b`: theorem doubly_negated(p: Prop): p implies not not p :=", expected "dou
test_proof_wanted.wax: at_index(xs: vector(int, n), i: int, inside: i < n = by auto): int := xs#i: got line 52:50: nothing defines n, neither the program nor the library: at_index(xs: vector(int, n), i: int, inside: i < n = by auto): int := xs#i, expected it compiles
wax/test_theory_prelude_checked_wanted.wax: half is two quarters: 1/2 == 2/4: got "halves: typing gave the kernel no term of it, the kernel only assumes quotient (Pure), so a proof cannot compute it", expected "halves: Proved"
test_proof_wanted.wax: law circle_area: area(Circle(2)) == 4 := refl: got line 69:1: the kernel refuses what typing made of this function: refused by value type: circle_area is declared a area(narrowed(Circle(Figure.Circle(2), "this value is of another shape than the Circle wanted at test_proof_want
test_proof_wanted.wax: law double_even(n: nat): Even(double(n)) :=: got line 9:24: this gives Even(0), the function says it gives Even(double(n)): a build reads no body of double, `wax verify` does: match n { zero => Even.zero; successor(k) => Even.step(double_even(k)) }, expected it compiles
test_proof_wanted.wax: law swapped(a: Prop, b: Prop, h: And(a, b)): And(b, a) := by and_swap: got line 27:46: nothing defines And, neither the program nor the library: law swapped(a: Prop, b: Prop, h: And(a, b)): And(b, a) := by and_swap, expected it compiles
wax/test_theory_elaborate.wax: only the language every program gets names the host's operations: a program's would be believed unproved: got "", expected "refused by host's operation"
test_proof_wanted.wax: second_of_three(): int := at_index([5, 6, 7], 2): got line 53:27: nothing defines at_index, neither as a function nor as a field of list<int>: second_of_three(): int := at_index([5, 6, 7], 2), expected it compiles
wax/test_proof_refusals_wanted.wax: wax verify: a broken law shows its counterexample: got "certificates: 0 hit, 156 unasked, 590 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
wax/test_proof_refusals_wanted.wax: wax verify: a by in a recursive proof's arm is answered: got no, expected yes
wax/test_proof_refusals_wanted.wax: wax verify: a law nobody proved is Tested: got "certificates: 0 hit, 163 unasked, 719 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
wax/test_proof_refusals_wanted.wax: wax verify: a law over nat is proved by induction: got "certificates: 0 hit, 179 unasked, 595 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
wax/test_proof_refusals_wanted.wax: wax verify: a law with its proof is Proved: got "certificates: 0 hit, 132 unasked, 549 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\ndouble_even: Proved", expected "double_even: Proved"
wax/test_proof_refusals_wanted.wax: wax verify: an unproven law shows as Unproven: got "certificates: 0 hit, 155 unasked, 590 kernel changed, 0 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"

Native wax built: yes (tree's wax1). Compiler packed: yes (wax1-5a14f7008f69087d, 6.8M). Setup 34 s. Run ~91 min (5434 s).
