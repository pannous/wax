# Do the kernel's rules prove a falsehood?  

Definitions, laws, opaque values and promises kept later prove none. No derivation of a falsehood is known for the rest, and no proof that there is none.  

| Theorem | In plain words | Axioms |  
|---|---|---|  
| `consistent_alone` (consistent.lean) | In a world that came by declarations one by one, some of them promised first, by the rules' own steps `declares` and `promises`, where nothing is only supposed, no term is a proof of `∀ A: Prop, A` | `propext`, `Classical.choice`, `Quot.sound`, `Cardinal.exists_inaccessibles` |  
| `Typed.sound`, with `Becomes.sound` and `Equal.sound` (sound.lean) | Every rule of the kernel, those of recursors, projections, eta, K, counts, shortcuts, quotients and texts too, holds in MetaLean in each world whose constants stand there: a typing is a typing, what computes to something is equal to it, what is equal is equal | `propext`, `Classical.choice`, `Quot.sound` |  
| `consistent_standing` (consistent.lean) | A world whose constants all stand in an environment of MetaLean without axioms of its own proves no `∀ A: Prop, A` | the same and `Cardinal.exists_inaccessibles` |  
| `World.Came.alone` (came_alone.lean) | A world that came by the rules and has no type with cases came by `declares` and `promises` alone, so `consistent_alone` speaks of it | `propext`, `Classical.choice`, `Quot.sound` |  
| `World.Came.quotient_kept` (came_alone.lean) | What was not declared when the quotients came is no promise, so no step gives it a value later | `propext` |  

`Cardinal.exists_inaccessibles` is MetaLean's one axiom: there are enough inaccessible cardinals to model the levels.  

`lake build` checks the first three. `check_drafts.py <folder>` checks the others against `World.Came` itself: it compiles the drafts that `history.lean` needs, in about half an hour on four cores.  
`take_rules.py --check` says whether `rules_taken.lean` is still the text of the rules.  

## The three derivations of a falsehood are refused  

Each used a step that now asks for more. By reading, but for the second:  

- A type without a case as the type of the texts: `literals` asks that the type has no block.  
- The type of the quotients given a value: `declares` puts itself only in the place of what waits, and `World.Came.quotient_kept` says that the quotients never wait.  
- A shortcut bound by laws only promised: `binds` asks that no promise waits.  

## What a constant must do to stand  

`Stands` (standing.lean) says it of MetaLean's equality alone. What is left of the goal theorem is to show it for each step of `World.Became`:  

- it has its declared type, and equals its value where it computes to one;  
- a recursor computes at each case to its rule; where it takes each proof for the one case, its type lies in Prop;  
- a type of one case and no index: its fields compute, have the types the case gives them, and make up each value of a plain one that is no proof;  
- a count is as many successors of zero; a text has the type of the texts;  
- the functions on texts, quotients and counts compute as the rules say.  

`consistent_alone` is the first instance, so the conditions are not void: every constant of such a world stands.  

Two conditions of `sound.lean` are about the rules themselves:  

- `Becomes.only` may give the case any arguments of the right type, constants included that the term never comes to. So where a recursor has K, all constants of the world must stand (`Takes`), not only those the term comes to. An order of the constants by what names what is then not enough for a world with promises.  
- `Becomes.expanded` asks for a level that is not Prop's, judged with variables the value may not reach; `only`, `field` and `fieldless` ask that these be reached (`Within`), and it does not. `Single.Stands.ranks` asks of the type instead that no judgement gives it another level. A header that ends in its level as written should have this; that is not proven.  

## Attacked and found to hold, by reading alone  

- `Becomes.iota` does not ask that the recursor is given as many levels as it has. A term that is not is not typed, and only typed terms are asked about.  
- `Becomes.only` leaves the arguments of the case it gives free to name variables not reached. Whoever uses what a term becomes asks that it stays within what the term reaches.  
- `Equal.projection` lets the two types differ whose field is taken. Two values that are equal have equal types, so they are one.  
- `Making.Asks` drops the parameters off the case's type as it is written, not as it computes. Where the two differ, the recursor's own type is not typed, and it must be.  
- A binder of a field that holds a type of the block cannot be the variable of a motive or a premise: its type would name the block, which positivity refuses.  
- An entered field may be the variable of another type of the block, where the case does not name that type. It is then only refused more.  
- A block that keeps a promise may meet a type whose value names that promise, a negative occurrence the check of the cases does not see. `Dependences.Joined` refuses it: what an id names cannot change.  
- A recursor whose motive's level has the name of a level of the block: the two are then one, which is less than it might say, not more.  
- The equations that fix the shortcuts, the divisions by zero and `0 ^ 0` among them, agree with what `Shortcut.Gives` computes, and each fixes the function's type at two open counts.  
- Any postulate of the type of the quotients is allowed by `Supposes_nothing`. That type has a value, so it supposes nothing false.  

## Where MetaLean may not be enough  

- Shortcuts. The laws of a function are proven, so they hold as propositions; the rule makes `f(3, 4)` and `7` one by definition. For a function whose value gets stuck on a proof, nothing says that MetaLean's `≡` has that equation. `Stands.shortcut` asks for it. A model in sets, where what is proven equal is one, would have it; MetaLean's syntax may not.  
- Quotients. MetaLean's quotient of a type in `Sort u` lies in `Sort (max 1 u)`, wax's in `Sort u`. The two differ at Prop, so wax's cannot be read as MetaLean's for a level that may be either.  
- Recursive or indexed propositions of one case with fields: MetaLean has no elimination of them into every level, wax does.  

## The way the model goes  

- `reading.lean`: a term is read as an expression of MetaLean. A free variable is read as whatever is given for it, so the hypotheses need no order; only what a term reaches must have its type there.  
- `standing.lean`: what a constant brings with it, and what it means that it stands.  
- `sound.lean`: `Typed` gives a typing, `Becomes` of a typed term an equality at its type, `Equal` of two typed terms an equality at the type of the first. Pi's injectivity and unique types are MetaLean's.  
- `consistent.lean`: each constant is read as the reading of its value, opaque or not, so no declaration is added to MetaLean's environment. The order is that of what names what, which has no circle, not the order of the declarations:  
  so a name may be promised first and get its value later, and what is only supposed meanwhile is of no concern.  

Not shown to stand: types with cases and their recursors, the counts, the int's cases, the quotients, the texts. A type of texts needs the truths, so it comes after types with cases, not before.  
MetaLean's environment then has to grow with each block, and MetaLean wants the recursive fields of a case last, where wax takes them in any order.  
The step for types with cases is not among the rules taken: `Inducted` rests on `familyKind`, which speaks of the objects of emitted code. A twin of the rules alone needs only what `familyKind` calls `fits`, as read: that a type and each of its cases is `Solid`.  
