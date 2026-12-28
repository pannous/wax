# Do the kernel's rules prove a falsehood?  

As they are stated, yes: two premises are missing. With both added, worlds of definitions, laws and opaque values prove none.  

| Theorem | In plain words | Axioms |  
|---|---|---|  
| `consistent_alone` (consistent.lean) | In a world that came by declarations one by one, each naming no level parameter but its own and none an operation on texts, where no postulate is left, no term is a proof of `∀ A: Prop, A` | `propext`, `Classical.choice`, `Quot.sound`, `Cardinal.exists_inaccessibles` |  
| `inconsistent` (falsehood_declared.lean) | The goal theorem is false: a world came by the rules, supposes nothing, and holds a proof of `∀ A: Prop, A` | `propext`, `Quot.sound` |  
| `definitions_prove_falsehood` (falsehood_declared.lean) | Three licensed definitions, with nothing supposed, are enough for a proof of `∀ A: Prop, A` | `propext`, `Quot.sound` |  

`Cardinal.exists_inaccessibles` is MetaLean's one axiom: there are enough inaccessible cardinals to model the levels.  

`lake build` checks the first. `check_falsehoods.py <folder>` checks the other two against `World.Came` itself: it compiles the drafts that `history.lean` needs, one of them, `shapes.lean`, with a repair of a proof: at this commit Lean does not take it as it is written.  
`take_rules.py --check` says whether `rules_taken.lean` is still the text of the rules.  

## Missing: a declaration's level parameters are its own  

`Licensed` does not ask that every level parameter named in a type or a value is among the declaration's `levels`. With `w` a parameter:  

1. `any := Sort(w)`, declared with no level parameter. Its `w` stays `w` at every use.  
2. `into(A: Sort(w)) := A` of type `Sort(w) → any`, and `out(A: any) := A` of type `any → Sort(w)`, each declared with the parameter `w`. Both are licensed, as `any` computes to `Sort(w)`.  
3. `props := out.{0}(into.{1}(Prop))` has the type `Prop` and computes to `Prop`. So `Prop` is a proposition.  
4. `proofs` makes any two values of a proposition equal, so `∀ A: Prop, A → A` equals `∀ A: Prop, A`, and the proof of the one is a proof of the other.  

The premise to add to `Licensed`: every level parameter of the type and of the value offered is among the declaration's. A block needs the same of its headers and cases.  
The kernel's own code asks it, as read: `levels_declared` in `wax/kernel/typing.wax`. `consistent_alone` has it as a premise.  

## Missing: what an operation on texts is declared as  

`Kind.By.texts` lets a constant of the kind `texts` have any type at all, and `Supposes_nothing` looks at postulates alone. So `c: ∀ A: Prop, A`, declared as the joining of texts, is a falsehood of one declaration.  
The premise to add: the joining has the type `text → text → text` and the comparing `text → text → truth`, at the world's own text and truths.  
The kernel's code does not ask it either, as read: `declared` in `wax/kernel/typing.wax` checks a `Row` as it checks an axiom, but `axioms of` does not name it.  
Whether a program can reach that, through a `prim` of another result type, is not tried.  

## Suspected, not proven here  

`World.Became.literals` takes any declared constant of type `Type` as the type of the texts. A type without a case, or a definition that computes to one, would then hold `"a"`.  
The premise to add: that constant is a postulate, and no later declaration keeps it as a promise.  

## The way the model goes  

- `reading.lean`: a term is read as an expression of MetaLean. A free variable is read as whatever is given for it, so the hypotheses need no order; only what a term reaches must have its type there.  
- `sound.lean`: `Typed` gives a typing, `Becomes` of a typed term gives an equality at its type, `Equal` of two typed terms gives an equality at the type of the first. Pi's injectivity and unique types are MetaLean's.  
- `consistent.lean`: each constant is read as the reading of its value, opaque or not, so no declaration is added to MetaLean's environment. The order is that of what names what, which has no circle, not the order of the declarations:  
  so a name may be promised first and get its value later, and what is only supposed meanwhile is of no concern.  

Not modelled: types with cases, recursors, projections, counts, quotients, texts. `consistent_alone` speaks of `World.CameAlone`: the step `declares` of `World.Became` from the empty world, with the two premises more.  
Its premise that no postulate is left is what `Supposes_nothing` says of such a world, which has no type with cases, no texts and no quotients.  
The step for types with cases is not among the rules taken: `Inducted` rests on `familyKind`, which speaks of the objects of emitted code.  
`Becomes.only` leaves the arguments of the case it gives free to name variables not reached. No falsehood was found by that, but a model of the inductive types meets it.  

## The falsehood of the earlier text  

`Fresh` once let a binder's body be read with a variable that a type further off still named: `K: Type`, `x: K`, `y: K`, `P: K → Prop`, `z: P(x)`, `f: P(y) → falsehood`, and `λ(K: Prop). f(z)`.  
`Fresh` now asks of all that the body reaches, and refuses that step: `f(z)` reaches `z`, `z` reaches `x`, and `x` names `K`.  
