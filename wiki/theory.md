also see notes/theory.md  

a∈A  a in A  
A⊂B  A < B, a extends b  
a is A <>  
f A→B {it∈A} domain A, codomain B  
f a∈A→B {}  
f a:A as B {}  
f(a:A) as B {}  


a = 3  
b = 4  
ask(q: Prop) := print q  # reads a <= b as the proposition.  
ask(a <= b)  # Lazy evaluation, just like the data and block types!  

A condition is a decidable proposition. With outcome bool via truthy  
A claim is a promise and a check is an action.  
Outside of fields, a property is a proposition with a hole in it:  
a statement about an unnamed value, waiting for one. Logicians call it a predicate.  
is_even(n: int): bool := n % 2 == 0  
is_even is the property/predicate: a function from a value to a proposition.  
is_even(4) is a proposition, made by filling the hole, and it is true.  

Types as properties via Curry–Howard, a type is a property of values. "x has type nat" and "x has property nat" are the same statement.  
Tagging and inheriting a marker are the same thing. X < Funny <> for x:X funny(x)  
for all x: X, funny(x) comma notation? for as simple lambda(x:X,block) with or without ','  
A property that varies per value gives a refinement, not a subclass  
A dynamic property carves out a subtype by value, the way nat carves n ≥ 0 out of int  

For us, a property is a function from a value to another value  
name(Person):=it.fullname, like a dynamic field  
Logical properties shall be called predicate throughout! P(x) with result bool if computable  
Laws. A law is a property claimed for every input:  

law commute(a:int, b:int): a + b == b + a  

In wax's "proved or checked" chain, a claim is settled in this order:  
• by computing it  ( 2+2==4)  
• by known facts  ( x=3; x>2)  
• by a proof          (x>2 => x>1 by transitivity?)  
• if none of those work, it becomes a run check, which adds Fail;  
• failing all of that, it is refused.  


=> ⇒  is implication inside the language ("if A then B"). It is already an alias of implies.  
|-  ⊢  means "provable from": A ⊢ B says B can be proved from A.  
		A law's parameters already say this: law widened(h: a ≤ b): a ≤ b + 1 reads a ≤ b ⊢ a ≤ b + 1.  
		Curry–Howard: ⊢  
|=  ⊨  means "law true in every model". It is about truth rather than proof, and is closest to wax verify checking on trial values, but NOT all!  
⊭  wrong  e.g. n*n > n  has counterexample n=0  
<= ⇐ implied(by) Currently unused  
⊣ (-|) is the reverse turnstile. It is mostly used for adjunctions in category theory, so the reverse direction isn't needed for logic.  
=| has no standard meaning.  

⊢ is still there: it is what the kernel does. When the kernel checks a law, it judges "in this context, this term has this type".  
That judgment is not a value  

Truth versus proof (⊨ versus ⊢).  
Some true statements about numbers have no proof (Gödel).  
That gap is real and no language design removes it, which is why wax verify can end at "Tested".  

unprovability is always relative to an axiomatic system.  
There is no absolutely unprovable true statement: one could always adopt the statement itself as an additional axiom  

BUT: There is no final, algorithmically specifiable, sound axiomatic system that captures all arithmetic truths.  

- Truth means that a statement holds, e.g. in the standard natural numbers  
- Provability means that a statement can be derived from a specified set of axioms using formal inference rules.  
We can establish truth using mathematical principles that go beyond the original axiomatic system.  

(a) == a  
[a,ø] == a  
So, in order to construct numbers Similar to Dedekind, we need  
2 := [1 1] or 2 ≈ [1 1] as 'unary representation' https://pi.math.cornell.edu/~dmehrle/notes/cornell/16fa/7410notes.pdf  
For us {1,1} not possible because sets/maps don't have order and don't have duplicates  
{1,ø} ?  


Imagine a set of name tags:  
I = {🐱, 🐶, 🐭}  
A species is a rule for making structures out of any finite collection of tags.  

For example, let P be the species of "lines" (species of linear orders often called L).  
Then P[I] is the set of all the "lines" (here: orderings / 3-vectors without duplicates  / permutations P[I] ) you can make with those three tags:  
🐱 🐶 🐭  
🐱 🐭 🐶  
🐶 🐱 🐭  
🐶 🐭 🐱  
🐭 🐱 🐶  
🐭 🐶 🐱  

Now suppose we rename the tags σ: cat becomes apple, dog becomes banana, and mouse becomes cherry. The line  
🐱 🐶 🐭  
becomes  
🍎 🍌 🍒  
The line has the same shape; only its labels changed. That is what the map σ* does: given a renaming σ, it tells us how to rename a structure. σ : I -> J  => σ* : P[I] -> P[J]  

id∗I = idP[I].  

Note that each σ∗ is invertible, and (σ∗)−1= (σ−1)∗  

If we have another relabeling τ, then  

Renaming in two steps gives the same result as doing both renamings at once: (τσ)* = τ* ∘ σ*.  

Leaving every tag alone leaves every structure alone: id* = id.  

The symmetric group Sₘ is simply the collection of all ways to rearrange m labels.  

Up to isomorphism, this family of Sₙ-sets contains the same information as a species: every n-element label set can be renamed to {1, …, n}  

The species vocabulary earns its keep when you want to build and count structures systematically. For example, you can describe a graph as having a set of vertices and a set of edges, or build a new structure by placing smaller structures inside the parts of a partition. Species has operations for combining such descriptions, and these operations connect directly to generating functions.  

So the new vocabulary isn’t needed because group theory is incapable of expressing the idea. It packages the group actions together with a convenient language for constructing and enumerating combinatorial objects.  

You can use graph theory too. For example, an ordering can be drawn as a directed path:  
a → b → c  
Renaming its vertices corresponds to relabelling the ordering. But you need to specify the representation.  

“a set of nonempty lists” describes a structure made from lists without first encoding lists and sets as graphs.  


P(0), P(1), P(2), …  
─────────────────── ω-rule  
∀n ∈ ℕ: P(n)  

The distinction is between  
∀n ∈ ℕ: PA ⊢ P(n̄)  
and  
PA ⊢ ∀n ∈ ℕ: P(n).  

The first quantifier operates outside the formal system, the second inside it.  
Also P(n) for arbitrary n ≠ there is one proof for all n, each n might need a different proof, which is the problem  