# proposition  

A proposition is an [[expression]] of type `bool`: it may be yes or no, alias of true or false.  

`3>2` true  
`√2 is rational` false  
`π + e is irrational` unknown  

Where a proposition computes, running it finds the final truth value;  
where a proposition doesn't compute (the [[effect]] `! Noncomputable`), only a proof can show it is true.  

A proposition "is of type bool" says what an expression means, In the same sense as `2 + 1` is an `int`: its value is 3, found by running it.  
`x > 0` is a bool the same way: it means yes or no for each x, and running it finds which  

```wax

```wax
type of (2 + 1)            // int: the expression means 3  
type of (x > 1)            // bool: the expression can be yes or no, dependent on x  
type of (0 > 1 + 2)            // bool, though a false one  
```

## predicates
A function to `bool` is a predicate: a proposition with parameters, run as a function:

`positive := it > 0` which is our short way of writing 
`function positive(n: int): bool := return n > 0`

`positive` is a predicate; `positive(5)` is a proposition. Computing it gives yes, and that proves it:

```wax
positive(n: int): bool := n > 0  
law five: positive(5) := refl          // computing positive(5) gives yes: proved  
if positive(x) { … }                   // the same function, run  
```

Propositions and predicates can be used as conditions in code flow like `if` `while`, or custom [[block]]s see [[truthiness]]  

[[refl]] is industry standard for reflection or reflectivity ( rfl in lean)
All proofs start from, or are anchored by, the trivial equality, and work their way backwards through equivalent transformation 
```
yes == yes  
1 == 1  
2 - 1 == 1  
..  
riemann  
```


Where a proof is wanted, a proposition is a type, and a [[proof]] of it is a value of that type. A true proposition has
proofs; a false one has none. Where data may come from a proof: [[decidability]]  

`Prop` is the [[universe]] of propositions  

# Writing propositions

| a proposition | says | a proof of it is |
|---|---|---|
| `a == b` | a and b are equal | `refl`, when both sides compute to the same |
| `A and B` | both hold | a proof of each |
| `A or B` | one holds | a proof of one of them |
| `A implies B` (also `A ⇒ B`) | B holds whenever A does | a function from proofs of A to proofs of B |
| `not A` | A does not hold | a function from proofs of A to a proof of `False` |
| `for x: T` on a line before `P(x)` | P holds of every x | a function giving a proof for each x |
| `exists x: T where P(x)` | P holds of some x | an x and a proof of P for it: `Exists.witness(2, refl)` proves `exists n: nat where n + n == 4` |
| `True` | nothing | `True.intro` |
| `False` | everything | none: there is no proof of False |

`for` can be substituted with `∀` everywhere, including declarative statements `∀ i in 10: print i`
`exists` can always be written as `∃`, canonical depending on `wax format` taste. (see --help for own [[style-guide]] rules)
<!-- todo ∃ in normal code ∃ friend {it.age>34} ? -->

```wax
law both: 1 < 2 and 2 < 3  
law some_sum: exists n: nat where n + n == 4  
law doubled:  
  for n: nat  
  n + n == 2 * n  
```

`for n: nat` before a statement is the same as a parameter: `law doubled(n: nat): n + n == 2 * n` says it too  
Without a name the item of a loop is `it`, as in `for 1..10: print it`. A law names its parameter:  
`law zero_added(n: nat): n + 0 == n`.  

# Equality

`a == b` is the proposition that a and b are equal. Its one proof is `refl`, which proves `a == a`; it proves `a == b`
too whenever a and b compute to the same value:

```wax
law four: 2 + 2 == 4 := refl  
law five: 2 + 2 == 5 := refl     // refused: 2 + 2 computes to 4, not 5  
```

`==` is a type's own test. For enums, classes, lists, texts and whole numbers it is the test wax derives from their
parts, and that test is equality: equal values by it can stand for each other everywhere, and laws rewrite with it  
Floats are the exception: `y == y` is no when y is NaN  

Equal values can stand for each other everywhere: in a value, in a type, in a proof. Two functions are equal when they
give equal results for every argument; two propositions are equal when each implies the other  

# Conditions

A comparison in an `if`, a `while` or a place that wants a bool is a proposition that wax decides: it computes yes or
no. Inside the branch, the condition is a known fact:

```wax
line = read_line()  
if #line == 1 { c: char = line }   // fine: inside the if, #line == 1 is known  
```

An `if` or a `while` on a proposition that cannot be decided is refused, naming it:

```wax
if exists n: nat where n * n == 2 { … }     // refused: wax cannot decide whether some n has n * n == 2  
```

# Families of propositions

An [[enum]] can define a proposition with an argument, by saying how it can be proved:

```wax
enum Even: nat -> Prop { zero: Even(0), step(e: Even(n)): Even(n + 2) }  
```

`nat -> Prop` after the name says that Even takes a number and gives a proposition; each case says which one it
proves. `n` in `step` is a letter the compiler finds  

`Even(0)` is proved by `Even.zero`, `Even(4)` by `Even.step(Even.step(Even.zero))`, and `Even(3)` has no proof  

Two such enums may name each other; here Even is defined together with Odd:

```wax
enum Even: nat -> Prop { zero: Even(0), next(o: Odd(n)): Even(n + 1) }  
enum Odd: nat -> Prop { next(e: Even(n)): Odd(n + 1) }  
```

# What a proof keeps to itself

All proofs of one proposition are equal: a proof says *that* something holds, never anything more. So no value can
be read out of a proof:

```wax
which(p: A or B): bool := match p { left(a) => yes; right(b) => no }    // refused: a proof cannot decide data  
```

To know which side holds, test it as a condition, or prove it as data with a value of `A or B` in a [[type]], not in
`Prop`  

For the same reason, the x of an `exists` stays inside proofs; 
Having proved that something exists does not yet automatically mean we get an example of that something, 
a program that needs the x computes it. 

Where data may come from a proof, and how a condition is both a bool and a proposition: [[decidability]]  

# Logic with excluded middle

wax's logic is classical: "A or not A" holds for every A, and an x may be chosen from an `exists`. 
Every proof that uses them names them in its report ([[proof]] "What a proof rests on"), 
and a value defined through them is Noncomputable ([[effect]]): proofs use it, code never runs it ([[decidability]])  
`use constructive` makes a program's proofs constructive: a proof resting on excluded middle or on a choice is
refused, naming the axiom; its other proofs stand. Without it, logic is classical.

# Words around propositions

- **proposition**: an expression of type `bool`; it means yes or no  
- **predicate**: a function to `bool`, a proposition with parameters  
- **[[proof]]**: evidence that a proposition is yes, a value of its type  
- **[[law]]**: a claim about the program, tested where it can be, proved where it can be; never stops a run.
- **claim**: a proposition seen as a question; its answer is a `bool`, known or not ([[decidability]])   Same as `law` and `conjecture` for now.
- **`theorem`**: a proposition that must be proved; refused without a proof (alias: lemma, corollary for smaller ones )
- **`axiom`**: taken as true without proof; named in every report resting on it  
- **`assume`**: keyword, an assumption used in a theorem which can be led to ad absurdum contradiction 
- **`not A`**: A leads to a contradiction  
- **Noncomputable**: a proposition no algorithm decides; only a proof shows it ([[effect]])  
- **`wax verify`**: one verdict per theorem, law and axiom: Proved, Tested, FAILED, Untested, Unproven, Axiom  
- **`unproven`** (also `sorry`, `pending`): a proof left open, to fill later; the theorem 'passes' as Unproven meanwhile
  - **`test`**: a soft check: counted and reported, the run goes on  
  - **contradiction**: a proof of `False`; from it, anything follows (`match p {}`), in code that never runs  
- **`assert`**: computes a condition when the program runs, stops it when false; aliases: require, check
   [[assert]] is also used as proof by type checker: after it, the condition is known ([[decidability]]) disappears in optimized builds!

See also: [[proof]] · [[law]] · [[type]] · [[subtype]] · [[dependent]] type · [[universe]] ·  [[decidability]] · [[effect]]