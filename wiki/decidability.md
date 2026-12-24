# decidability  

A [[proposition]] is an [[expression]] of type `bool`: it may be yes or no.  
However, we do not always know the answer. Sometimes it can be computed, sometimes it can be proven, but sometimes we  
don't know it yet or [just cannot know](https://en.wikipedia.org/wiki/G%C3%B6del's_incompleteness_theorems). In that sense, a proposition is the claim/question, and bool is the answer.  

A program runs only what an algorithm computes in finite steps. A proof may say more: it may speak of every number,  
and reason that every statement is true or false. This page is where the two meet.  

# computability  
A condition over finitely many values computes too: every item of a list, every number below a bound, each a loop.  
So does one over a finite type: `bool`, an enum, a range, `i64`, a subtype of these. Where it runs, it walks the  
values one by one and never makes a list of them, so a range of a hundred billion or the lines of a large file cost  
no memory. A law over a finite type is proved like any law; it is proved by running it only when its proof says so,  
`law one_neutral: ∀ Z5: it * 1 == it := refl` (`refl` proves what computes, [[proposition]] "Equality"), while  
`law zero_added: ∀ i64: it + 0 == it` is proved by reasoning and never run. One statement, both worlds.  
A law written without a proof is left to `wax verify`, which reasons first and runs the statement only when reasoning  
fails and the type has few values (`--run-limit`, a million by default): `Z5` runs, `i64` never does.  
A type knows how many values it has from how it is made: an enum's cases, a range's bounds, and for a class the  
product of its fields' types, so a class of finite fields is finite with nothing more said.  

"All numbers can be written as the unique product of primes"  

A statement `for n: nat` over every number is a bool no algorithm computes: no algorithm runs through all numbers.  
Whether a bool does not compute is an [[effect]] , **Noncomputable**. An `if` or a `while` on a Noncomputable bool is  
refused, naming it; prove it instead ([[law|laws]]).  

# Proofs reason classically  

Every bool is yes or no, so a proof may take "A or not A" for every A ([[proposition]] "Logic with excluded middle").  
A value defined that way is Noncomputable: it exists in statements and proofs, never in code that runs.  

```wax
halts(f: nat -> nat): bool ! Noncomputable := if exists n: nat where f(n) == 0 { yes } else { no }
law h: halts(x => 0) == yes := …        // fine: a proof may speak of it
print halts(g)                          // refused: halts is Noncomputable, resting on excluded middle
```

`! Noncomputable` beside the result type is a claim the compiler checks, like any effect: without it, the compiler  
finds the effect itself.  

# Data from a proof  

All proofs of one proposition are equal and none is kept when the program runs. So a value may depend on *whether* a  
proof exists, never on *which* proof it is. Data comes from a proof in four ways:  

1. **A proof with nothing to choose.** A proposition whose proofs have one form, built of proofs only: an equality,  
   `and`, `True`, `False`. An equality turns a value of one type into the same value of the other; a proof of `False`  
   gives any value, in code that never runs.  

   ```wax
   cast(e: A == B, x: A): B := match e { refl => x }
   impossible(p: False): int := match p {}
   ```

2. **Recursion on a proof that it ends.** A function may recurse along a proof that its recursion stops, and computes  
   by following it.  
3. **A decision.** A function that computes the answer and carries the proof with it: `yes(proof of P)` or  
   `no(proof of not P)`. Programs branch on the answer; the proof rides along. `assert(c)` is one: it computes c, and  
   the code after it knows c holds.  

   ```wax
   n = read_number()
   assert(n > 0)
   f(n)                                 // f(n: positive) is given its proof by the assert
   ```

4. **A classical value in a proof**, as above: never run.  

Refused, because the value would depend on which proof it got:  

```wax
which(p: A or B): bool := match p { left(a) => yes; right(b) => no }  // refused by elimination
w(p: exists n: nat where n > 0): nat := p.first                       // refused by elimination
```

To know which side holds, decide it (way 3); to have the x, compute it.  

# Why this way  

- One `bool` for conditions and propositions: the compiler knows which ones compute, as it knows every effect.  
- Classical proofs prove more, and stay sound, because no program can branch on what they assume.  
- Proofs cost nothing at run time, because no value depends on which one was given.  

See also: [[proposition]] · [[proof]] · [[effect]] · [[subtype]]  
