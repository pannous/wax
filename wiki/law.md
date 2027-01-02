# Laws: progressive verification  

```wax
square(x) := x*x
law square(-x) == square(x)
```

A `law` states a property once. Its assurance rises without touching the source.  

A name nothing defines stands for every value of the type its use asks for: with `fact(n: int)`, the n of  
`law fact(n) > 0` is an int. Where nothing says, it is a whole number. The verdict shows the type, `for every x: int`.  

A law needs no proof: it is a hint, tested where it can be, and it never stops the program. A statement that must  
be proved is a `theorem` ([[proof]]).  

A law takes a proof too, with a name or without one. `by` gives its steps ([[proof]]), `:=` any proof:  

```wax
fibonacci(n: nat): nat := if n < 2 then 1 else fibonacci(n - 1) + fibonacci(n - 2)
law fibonacci(n) > 0 by induction
law grows(n: nat): fibonacci(n + 1) >= fibonacci(n) := by induction
```

A law can also have a name, with one `for` line per variable; it is the same law as the short form, and the name  
labels its reports:  

```wax
twice(x) := x + x
law twice_doubles:
  for x: int
  twice(x) == 2 * x
twice 4    // 8
```

A proof can live apart from its law. `law k: 2 + 2 == 4` states it, and `proof k: reflexivity`, anywhere in the  
program or in a module it uses, proves it by the law's name. A law has at most one proof, and a `proof` that names no  
law is refused, naming the law it looks for. A build that leaves the proof module out still runs: each law is then  
checked as a law without a proof, and `wax verify` lists the laws whose proof is not loaded.  

A library keeps its laws and proofs next to it: in files such as x.laws.wax and x.proof.wax beside x.wax, or in  
laws and proofs folders beside it. A normal build ignores them; `wax verify` checks them.  

## Checking a law  

`wax verify file.wax` tests each law, then proves it. It prints a verdict per law and exits 1 when a law fails, or with `--strict` when one is not proved:  

- `Proved`: the law holds for every value; wax checked its proof.  
- `FAILED … counterexample x=1`: a tested value breaks the law.  
- `FAILED, 2 + 2 is 4, not 5`: a law without parameters is false.  
- `Tested`: every tested value holds, but no proof was found.  

When you run a file, wax also checks the laws written in it and prints the ones that are false. `wax verify` prints a  
verdict for every law.  

A law compares the values; it does not promise that both sides finish without an error.  

A parameter whose type is a statement, a hypothesis like `h: b != 0`, limits the tried values to those where it holds:  
`law guarded(b: int, h: b != 0): b / b == 1` is Tested, and `law low(a: int, h: a <= 1): a < 1` is  
`FAILED, counterexample a = 1`.  
A law is also tried on the whole numbers it names and the two beside each: `law implied(a: nat): a < 4 implies a < 3` is  
`FAILED, counterexample a = 3`.  
A parameter of a subtype is tried only on its parent's values that meet its condition: `law broken(n: nat): n * n > n`  
is `FAILED, counterexample n = 0`, and no negative number is tried.  

wax proves a law by computing it, by earlier laws, and by its provers: sums and comparisons of whole numbers, and  
induction over a recursive function's own recursion. Floats and `/` stay at Tested. A proof knows a name's value only  
when the program sets it once: after `n = 1; n = 2` no law about n is Proved, only Tested. All the verdicts, and proofs  
written by hand, are on [[proof]].  

A law over any function, `law same(f: (int) -> int, n: int): f(n) + 0 == f(n)`, is proved for every `f` that only  
computes its value. One that prints, reads a file or never ends may break it, so the verdict says  
`Proved, for every f that only computes`.  

A law proved before is a lemma of the laws after it. `fact(n) > 0` stays Tested alone; with a helper law first, both  
are Proved:  

```wax
fact(n) := if n <= 0 then 1 else n * fact(n - 1)
law x > 0 and y > 0 implies x * y > 0
law fact(n) > 0
```

`implies` is also written `⇒`.  

<!-- samples/laws/project_laws.wax is the project's own contract, owned by people: agents check it, never edit it. -->  

<!-- ## Prior art: Bend/HVM  

[Bend](https://github.com/bendlang/bend) 2 (HigherOrderCO, Victor Taelin) states laws the same way: `law name: for x: T {lhs == rhs}`,  
proved by a def of the same name (reflexivity, rewrites, a recursive call as the induction hypothesis), checked by its  
Lean-verified kernel BendTT. Its project convention, a `LAWS` file the human writes and a `PROOF` file the AI writes,  
with `ALL PROOFS CHECK` as the gate, is the model for wax's next steps: the `for x: T` quantifier and proofs as defs  
for recursive functions. Ideas taken, no code copied.  
-->  

<!-- ## Next  

- Attach laws to `FunctionDecl` in `src/semantic/` once that IR exists. Persist the verdict in the Wasp-serialized artifact.  
- Use an SMT backend (z3 is installed) as a faster prover for linear and bitvector laws.  
- Asserted mode checks concrete call sites at compile time. It doesn't yet check values computed at runtime inside the WASM module.  
- Lawful lifting: broadcasting is allowed only where functor laws are Proved.  
-->  
