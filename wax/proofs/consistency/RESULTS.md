# Do the kernel's rules prove a falsehood?  

Definitions, laws and opaque values alone prove none. With types that have cases the rules as they are stated do: three steps of `World.Became` each lack a premise.  

| Theorem | In plain words | Axioms |  
|---|---|---|  
| `consistent_alone` (consistent.lean) | In a world that came by declarations one by one, by the rules' own step `declares` and nothing asked beside it, where no postulate is left, no term is a proof of `∀ A: Prop, A` | `propext`, `Classical.choice`, `Quot.sound`, `Cardinal.exists_inaccessibles` |  
| `World.Came.alone` (came_alone.lean) | A world that came by the rules and has no type with cases came by that step alone, so `consistent_alone` speaks of it | to be checked beside the drafts: `check_drafts.py` |  
| `a_text_proves_falsehood` (falsehood_declared.lean) | From every world with the two truths, a type without a case and no type of texts yet, one step of the rules gives a world that supposes nothing and proves `∀ A: Prop, A` | to be checked beside the drafts: `check_drafts.py` |  
| `quotients_prove_falsehood` (falsehood_declared.lean) | From every world with an equality and no quotients yet, two steps of the rules give a world that supposes nothing and proves `∀ A: Prop, A` | to be checked beside the drafts: `check_drafts.py` |  
| `promised_laws_prove_yes_is_no` (falsehood_declared.lean) | From every world with the counts, the truths and an equality, eight steps of the rules give a world that supposes nothing and proves `yes = no` | to be checked beside the drafts: `check_drafts.py` |  

`Cardinal.exists_inaccessibles` is MetaLean's one axiom: there are enough inaccessible cardinals to model the levels.  

`lake build` checks the first. `check_drafts.py <folder>` checks the others against `World.Came` itself: it compiles the drafts that `history.lean` needs.  
`take_rules.py --check` says whether `rules_taken.lean` is still the text of the rules.  

The last three start from a world that is given: that such a world comes by the rules, with its types and their recursors, is not proven here. The goal theorem is false as soon as one does.  
What they ask of that world stands in their statements; `World.Ready` says that its new ids are free and that what its declarations name is declared.  

## Missing: the type of the texts is no type of a block  

`World.Became.literals` asks that the type of the texts is a postulate. A type with cases is one too, as `Kind` has no other word for it. So with `never`, a type without a case:  

1. `literals` takes `never` as the type of the texts, and `""` is a value of it.  
2. `never`'s recursor, given `λ(it: never). ∀ A: Prop, A` and `""`, is the falsehood.  

The premise to add to `literals`: `world.block text = none`. `World.Free` already refuses a block at that id later.  
The kernel's code takes one fixed type of its own, as read (`literals` in `wax/core/type_notation.wax`), so it is not open to this.  

## Missing: the quotients are no promise  

`World.Free` lets a declaration take the place of any postulate of its levels and type that has no block and is not the type of the texts. The type of the quotients is one. So once the quotients are in:  

1. `quotient(T, r) := T → T`. It has the right type, and names nothing.  
2. Then `quotient.of` makes of each proposition P a function `made(P): Prop → Prop`, and `quotient.induct` says that every such function is made of one.  
3. `P ↦ ¬ made(P)(P)` is made of none: Cantor's argument.  

The premise to add to `World.Free`: the postulate is a promise. The type of the quotients and their maker are none, no more than the type of the texts is. A world that keeps which ids are promised says all of it at once.  
The kernel's code does so, as read: `added` in `wax/kernel/environment.wax` puts a declaration only in the place of a name in `promised`, and the quotients never are.  

## Missing: the laws of a shortcut are proven, not promised  

`World.States` asks that the laws of a shortcut are declared, and a postulate is. `World.Became.binds` does not say in the dependences that the function now rests on them. So:  

1. `f(m, n) := yes`, and the three laws of `atMost` for f, each only supposed. The second, `f(m + 1, 0) = no`, is wrong.  
2. `binds` lets f be computed as `atMost`. Now `f(1, 0)` computes to `yes` by its value and to `no` by the shortcut.  
3. So `yes = no` has a proof, and each law gets one from it. No law names itself, so no circle is seen. Nothing is supposed any more.  

The premise to add to `World.States`: the law has a proof, and nothing that the law or its proof rests on is still supposed. The second half matters: a law proven from a promised lemma leads to the same.  
The kernel's code declares each law as a theorem with its proof just before it binds, as read: `shortcut_fixed` in `wax/kernel/counting.wax`.  

## Attacked and found to hold, by reading alone  

- `Becomes.only` leaves the arguments of the case it gives free to name variables not reached. Whoever uses what a term becomes asks that it stays within what the term reaches, so a model can be asked to hold of the variables of both.  
- A block that keeps a promise may meet a type whose value names that promise, a negative occurrence the check of the cases does not see. `Dependences.Joined` refuses it: what an id names cannot change.  
- A recursor whose motive's level has the name of a level of the block: the two are then one, which is less than it might say, not more.  
- The equations that fix the shortcuts, the divisions by zero and `0 ^ 0` among them, agree with what `Shortcut.Gives` computes.  

## The way the model goes  

- `reading.lean`: a term is read as an expression of MetaLean. A free variable is read as whatever is given for it, so the hypotheses need no order; only what a term reaches must have its type there.  
- `sound.lean`: `Typed` gives a typing, `Becomes` of a typed term gives an equality at its type, `Equal` of two typed terms gives an equality at the type of the first. Pi's injectivity and unique types are MetaLean's.  
- `consistent.lean`: each constant is read as the reading of its value, opaque or not, so no declaration is added to MetaLean's environment. The order is that of what names what, which has no circle, not the order of the declarations:  
  so a name may be promised first and get its value later, and what is only supposed meanwhile is of no concern.  

Not modelled: types with cases, recursors, projections, counts, quotients, texts. A type of texts needs the truths, so it comes after types with cases, not before.  
MetaLean's environment then has to grow with each block, and MetaLean wants the recursive fields of a case last, where wax takes them in any order.  
The premise of `consistent_alone` that no postulate is left is what `Supposes_nothing` says of such a world, which has no type with cases, no texts and no quotients.  
The step for types with cases is not among the rules taken: `Inducted` rests on `familyKind`, which speaks of the objects of emitted code. A twin of the rules alone needs only what `familyKind` calls `fits`, as read: that a type and each of its cases is `Solid`.  
