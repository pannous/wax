# Do the kernel's rules prove a falsehood?  

They do, as `rules.lean` states them. The question of a model waits for a repaired `Fresh`.  

| Theorem | In plain words | Axioms |  
|---|---|---|  
| `falsehood_proven` | In every world, with no variable supposed, a term has the type `∀ A: Prop, A` | `propext`, `Quot.sound` |  

`lake build` here checks it with Lean 4.34.1 alone; `take_rules.py --check` says whether `rules_taken.lean` is still the text of the rules.  

## The rule that is wrong  

`Fresh` lets a binder's body be read with a variable that is in use, as long as no variable *named in the body* has a type that names it.  
It does not look at the types of the variables those types name.  

1. Suppose `K: Type`, `x: K`, `y: K`, `P: K → Prop`, `z: P(x)`, `f: P(y) → falsehood`.  
2. In `λ(q: Prop). f(z)` the body names `f` and `z` only, whose types name `P`, `x` and `y`, not `K`. So `Fresh` allows `K` itself for `q`.  
3. Under that binder `K` is a proposition, so `x` and `y` are two proofs of it, and `proofs` makes them equal.  
4. So `P(x)` equals `P(y)`, `f(z)` has the type `falsehood`, and `(λ(q: Prop). f(z))(falsehood)` proves it with `K` a type again.  
5. With `Prop`, a true and a false proposition, and the identity for `K`, `x`, `y` and `P`, that is a closed proof of `∀ A: Prop, A`.  

No declaration is used, so every world has it, the empty one that `World.Came` starts from included.  

## What would close it  

`Fresh` can ask of every variable the body *reaches* (`Reached`) what it asks of those the body names: here `f` reaches `y`, whose type names `K`.  
Asking that the variable has no type yet closes it too, but such a premise is lost when more variables are supposed (`Fresh.later`).  
Neither is proven to be enough.  

The kernel's own code does not take this step, as read, not proven: `hypothesis` in `wax/kernel/environment.wax` adds to a list that only grows  
and names the variable by its place there.  
