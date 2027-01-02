A proof shows that a [[proposition]] holds. In wax a proof is a value, and its type is the proposition it proves: a  
program that has the right type is a proof. A build searches no proof: it compiles and runs the program, and  
`wax verify` checks the proofs apart from it, alongside or later, so a proof still in the making never stops the  
program. `wax verify` leaves a certificate of the program beside it. When you run a file, wax also checks its laws and  
theorems beside the program and prints the ones that are false; the program runs on.  

# Theorems, laws and axioms  

A [[law]] states a proposition. It needs no proof: wax tests it where it can and proves it where it can, and a  
law nobody proves is a hint that never stops the program:  

```wax
double(n: nat): nat := match n { zero => 0; successor(k) => double(k) + 2 }
law double(n) == n + n
```

A `theorem` must be proved: its proof follows `:=`, and `wax verify` refuses a theorem without one:  

```wax
theorem double_even(n: nat): Even(double(n)) :=
	match n { zero => Even.zero; successor(k) => Even.step(double_even(k)) }
theorem zero_right(n: nat): n + 0 == n    // refused by wax verify: a theorem must be proved
```

`theorem name(parameters): statement := proof` is a function: for each `n` it gives a proof of `Even(double(n))`. A  
law may carry a proof the same way, and is then proved like a theorem. Its proof may also stand apart, `proof k: reflexivity`, even in  
another module ([[law]]).  

A parameter whose type is a statement is a hypothesis: `h: a <= b` is a proof of `a <= b` the law may use.  

```wax
law widened(a: nat, b: nat, h: a <= b): a <= b + 1
```

An `axiom` is assumed: see "What a proof rests on" below.  

# Ways to prove  

**By computing.** `refl`, also written `reflexivity`, proves an equation whose two sides compute to the same:  

```wax
theorem four: 2 + 2 == 4 := refl
theorem double_three: double(3) == 6 := refl
```

**By cases.** A `match` proves a statement for each case of a value; it must cover every case.  

**By an equation.** A proof matches a proof of `a == b` by its one case, `refl`: in that arm b is a, so what is  
left to prove is the statement with a in b's place.  

```wax
theorem turned(T: Type, a: T, b: T, h: Equal(T, a, b)): Equal(T, b, a) := match h { refl => Equal.refl(T, a) }
theorem chained(T: Type, a: T, b: T, c: T, ab: Equal(T, a, b), bc: Equal(T, b, c)): Equal(T, a, c) := match bc { refl => ab }
```

**By induction.** Inside its own proof, a theorem may call itself on a smaller value: `double_even(k)` above is the  
statement for `k`, used to prove it for `successor(k)`.  

**By other laws.** A proved law is used by calling it, like a function: `add_commutes(a, b)` is a proof of  
`a + b == b + a`.  

**By a library law.** The prelude names the facts about `÷` and `%` for `by`: `euclidean_identity` (`a == (a ÷ b) * b + a % b`),  
`remainder_below` (`a % b < abs(b)`) and `remainder_nonnegative` (`0 <= a % b`), each for a `b` that is not 0.  

**By steps.** `by` runs the steps it names, one after the other, each on what the steps before it left to prove. A  
law's name is a step: it proves the statement where the law states it, and where both are equations it rewrites the  
statement's parts that match the law's left side into its right side. `auto` tries every step wax has until the  
statement is proved; `grind` is another name of it. A `by` alone names no step and is refused; the fix-it writes  
`by auto`.  

```wax
theorem swap(a: int, b: int): a + b + 0 == b + a := by add_zero, add_commutes
theorem again(a: int): a + 0 + 0 == a := by auto
```

wax's own steps are named like laws: `computing` proves an equation whose two sides compute to the same,  
`induction` proves a statement for each case of its first parameter, and `arithmetic` proves sums and comparisons of  
numbers from the facts at hand. Facts that no number meets prove any statement. A statement about a function defined  
by `match` is proved at each of its arms. `wax verify` tries `auto` on a law written with no proof.  

**Step by step.** Each line states one step and its reason. The last line states the result:  

```wax
theorem swap_steps(a: int, b: int): a + b + 0 == b + a :=
	a + b + 0 == a + b by add_zero
	a + b == b + a by add_commutes
	a + b + 0 == b + a by equal_transitive
```

**From a hypothesis.** `assume h: A` inside a proof takes A as given and names its proof h for the lines after it; the  
proof that follows shows the statement from it. It is a parameter written where the reasoning needs it: the proof  
is `(h: A) => …`. Assuming the opposite and reaching a contradiction proves `not A`:  

```wax
theorem doubly_negated(p: Prop): p implies not not p :=
  assume a: p
  assume no_a: not p
  no_a(a)                    // a contradiction, a proof of False: so not p cannot hold
```

**Left open.** `unproven` (also `sorry`, `pending`) states something wax has no proof for. Other proofs may use it, and `wax verify` shows  
every one of them as resting on it:  

```wax
theorem hard(n: nat): n * n >= n := unproven
```

# Checking proofs: `wax verify`  

`wax verify file.wax` prints one verdict per theorem, law and axiom, then the conditions left to the run, and last a  
line of what the verdicts rest on, `rests on: choice, …`:  

- `Proved`: it holds for every value; its proof was checked, or the provers found one. A proof that uses an axiom  
  stays Proved and names the axioms it rests on: `uses_choice: Proved, rests on choice`.  
- `Tested`: a law every tested value holds; nobody has proved it yet.  
- `FAILED, counterexample n = 1`: a tested value breaks a law.  
- `Untested`: a law no value could be tried on, or whose trial ran out of stack or time.  
- `Unproven`: it rests on an `unproven`; only an `unproven` makes a law Unproven.  
- `Axiom`: taken as true.  

It exits 1 when a law fails. A wrong proof is refused by `wax verify`, showing the statement it proves  
and the one it should:  

```wax
theorem wrong(n: nat): Even(double(n)) := Even.zero    // refused: Even.zero proves Even(0), not Even(double(n))
```

A proof also fits where its value is only provably equal to the one stated: `Even(double(k) + 2)` proves  
`Even(double(k + 1))`. `wax verify` finds the equality and names it; where it finds none, the refusal says which one is  
missing.  

**A second opinion.** `wax verify --lean out.lean file.wax` also writes everything wax's kernel accepted for the file,  
the library's words and the file's laws with their proofs, as a [Lean](https://lean-lang.org) file, every term written  
out in full and wax's whole numbers as Lean's `Nat`. `lean out.lean` checks it all again with nothing of wax; where it  
refuses, the line it names is the declaration the two kernels disagree on. With `--questions` the file also states each  
law wax could not prove, as a theorem whose proof is `sorry`, for Lean to prove. `wax verify --answers answers.jsonl  
file.wax` takes laws another prover has proved, each from a signed record ([[certificate]]).  

# What a proof rests on  

## Trusted certificates and compiled theorems  

wax uses a benevolent trust model. A certificate or a compiled theorem is a trusted producer's attestation that its  
proof was checked. Reusing it does not require carrying the proof or checking it again. Certificate checks establish  
that the attestation still applies to the statement and its dependencies; they do not repeat the proof check.  

This trust is intentional. Checking a new proof and accepting a trusted attestation are different operations.  
Neither changes what a theorem rests on: assumptions remain explicit in `axioms of` and proof reports. A `Proved`  
verdict may therefore reuse trusted evidence rather than construct or check the proof afresh.  

When the sender may lie, `wax proof fees.laws.wax` believes nothing they say. You write the laws in `fees.laws.wax`;  
they send their source and the proof, `fees.proof`. Two independent checkers must agree. If the source changes  
afterwards, check it again.  

`axioms of` lists every axiom a law or a function rests on:  

```wax
axioms of double_even         // []
axioms of hard                // [hard], unproven
```

`axiom name: statement` adds an axiom: a statement taken as true without proof. It is the only way to add one, and  
every report that rests on it names it.  

```wax
axiom twin_primes:
	for n: nat
	exists p: nat where p > n and prime(p) and prime(p + 2)
```

A function computed inside a proof gives the value it gives when the program runs: `fold` combines the items left to  
right and `map` gives the same list in a law as in a run, so `law folded: [1, 2, 3].fold(0, (total, x) => total * 10 + x) == 123 := refl`  
holds and so does `print(…)` of it.  

# A proof computes and ends  

A proof must be a value: a function that may run forever, raise an error or act on the world proves nothing, and is  
refused where a proof is wanted ([[effect]]):  

```wax
loop(): False := loop()        // fine as a program: it runs, and has the effect Div
theorem oops: False := loop()      // refused: loop may not end, and a proof must
theorem oops2: False := raise "no" // refused: a proof cannot raise
```

A `match` and a recursion over an enum that holds a list of itself, like `enum Tree { leaf(value: int), branch(children: list<Tree>) }`, compute in  
a proof as over any enum, and so do function values written in a law: `law t: twice(inc, 3) == 5 := refl`, or  
`twice(y => y + 1, 3)`.  

Only what is proved proves: a proof may use theorems, laws with a proof and axioms; one that uses a law without a  
proof is refused, naming that law.  

# What a proof may not do  

A proof that holds is accepted whatever its shape; a few shapes would let it prove anything, and wax refuses each,  
naming the rule that stops it:  

```wax
enum Bad { bad(f: Bad -> False) }        // refused by strict positivity: a type made of its own negation
enum Box: Type { box(A: Type) }          // refused by field universe: a field larger than its type
w(p: exists n: nat where n > 0): nat := p.first   // refused by elimination: the witness stays in the proof
law same: yes == no := refl              // refused by value type: two proofs are equal, two bools are not
law five: 2 + 2 == 5 := assert(2 + 2 == 5) // refused by effect: an assert runs, and may fail
nat.recursor(n: nat): nat := 0           // refused by name taken: the made words of a type are its own
law big: 2 ^ (2 ^ 64) == 2 ^ (2 ^ 64) + 1 := refl  // refused by gave up: too large to compute
```

A function type into data over a `Type(1)` is a `Type(2)`: only propositions may speak of every type at once. A  
type mentions no reading of the world (`Vector(int, read_number())` is refused by effect), a host operation such as  
`print` does not unfold in a proof, and nothing taken out of an `any` is a proof.  

# The recursor of an enum  

Every `match` and every recursion over an [[enum]] is made of the enum's recursor, `nat.recursor` for `nat`. A program  
rarely calls it; see [[enum]] "The recursor".  

See also: [[law]] · [[proposition]] · [[type]] · [[quotient]] · [[universe]]  
