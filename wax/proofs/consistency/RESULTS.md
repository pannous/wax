# Do the kernel's rules prove a falsehood?  

Definitions, laws, opaque values, promises kept later, types whose cases hold nothing or one value of the type itself, types with parameters such as `And`, `Or`, `Exists`, a pair or a list, texts and the counts' literals prove none. No derivation of a falsehood is known for the rest, and no proof that there is none.  

| Theorem | In plain words | Axioms |  
|---|---|---|  
| `consistent_alone` (consistent.lean) | In a world that came by declarations one by one, some of them promised first, by the rules' own steps `declares` and `promises`, where nothing is only supposed, no term is a proof of `∀ A: Prop, A` | `propext`, `Classical.choice`, `Quot.sound`, `Cardinal.exists_inaccessibles` |  
| `consistent_linked_plain` (chained.lean) | The same of a world that may also hold types without parameters or indices, each alone in its block, whose cases hold nothing or one value of the type itself, as a truth, a unit, an empty type and a count do, with their recursors into every level where their cases allow it; types with parameters, as `Pattern.all_stand` says them; and the texts, with what joins and compares them, and the counts with their literals | the same four |  
| `World.Came.linked` (came_linked.lean) | A settled world that came by the rules, without quotients, shortcuts and the int's cases, is as `consistent_linked_plain` asks, where its types with cases are such types, as links.lean and patterns.lean state them with their recursors. So such a world that supposes nothing proves no falsehood | `propext`, `Classical.choice`, `Quot.sound`, and `consistent_linked_plain` the same four |  
| `consistent_alone_vouched` (consistent.lean), `consistent_linked` | The same two where something is only supposed, once a value of its type vouches for each such postulate, and nothing comes back to itself by what declarations and these values name | the same four |  
| `worded_proves_no_falsehood` (vouched_example.lean) | One such world: `T: Type`, for which `Prop` vouches | the same four |  
| `truthful_proves_no_falsehood` (chained_example.lean) | One world with types: the two truths and their recursor into every level | the same four |  
| `Typed.sound`, with `Becomes.sound` and `Equal.sound` (sound.lean) | Every rule of the kernel, those of recursors, projections, eta, K, counts, shortcuts, quotients and texts too, holds in MetaLean in each world whose constants stand there: a typing is a typing, what computes to something is equal to it, what is equal is equal | `propext`, `Classical.choice`, `Quot.sound` |  
| `consistent_standing` (consistent.lean) | A world whose constants all stand in an environment of MetaLean without axioms of its own proves no `∀ A: Prop, A` | the same and `Cardinal.exists_inaccessibles` |  
| `Template.recursor_computes`, `Template.eta`, `Template.field_computes` (templates.lean) | In MetaLean, a type with parameters, whose cases hold values of types over these and at the end perhaps one value of the type itself, is declared; its type, its cases and its recursor as functions of all they take have the types wax gives such words, and the recursor computes at each case as its rule does; where it has one case that holds no value of the type, a value is no more than its fields | `propext`, `Classical.choice`, `Quot.sound` |  
| `Links.all_stand` (links_stand.lean) | Such a type, its cases and its recursor stand in every environment of MetaLean that declares it; so does the count type with its numbers | `propext`, `Classical.choice`, `Quot.sound` |  
| `Pattern.all_stand` (patterns_stand.lean) | A type with parameters, alone in its block and without indices, whose cases hold values of types that name nothing but the parameters and the fields before, and at the end perhaps one value of the type itself, stands with its cases, its recursor and its fields in every environment of MetaLean that declares it | `propext`, `Classical.choice`, `Quot.sound` |  
| `both_right`, `either_right`, `some_of_right`, `list_right` (patterns_example.lean) | `And`, `Or`, `Exists` as `lib/logic.wax` has it and a list are such types; the recursor of `And` and what a list's computes to are written out | the same three |  
| `Chain.joining_computes`, `Chain.comparing_computes` (texts.lean) | The texts as a type of MetaLean with a case for each letter: joining and comparing are functions of it that compute, on any two texts written out, as they do on the texts | `propext`, `Classical.choice`, `Quot.sound` |  
| `World.Came.alone` (came_alone.lean) | A world that came by the rules and has no type with cases came by `declares` and `promises` alone, so `consistent_alone` speaks of it | `propext`, `Classical.choice`, `Quot.sound` |  
| `World.Came.quotient_kept` (came_alone.lean) | What was not declared when the quotients came is no promise, so no step gives it a value later | `propext` |  

`Cardinal.exists_inaccessibles` is MetaLean's one axiom: there are enough inaccessible cardinals to model the levels.  

`lake build` checks all but the three of `World.Came`. `check_drafts.py <folder>` checks those beside `World.Came` itself: it compiles the drafts that `history.lean` needs, in about half an hour on four cores, and only once for each folder.  
`take_rules.py --check` says whether `rules_taken.lean` is still the text of the rules.  

`World.Came` is stated in the drafts, which Lean 4.34.1 compiles, and MetaLean needs Lean 4.38. So `World.Came.linked` and `consistent_linked_plain` are never in one file: that the two together say it of `World.Came` is read. They are apart only by the Lean that checks them. What the first gives and the second takes is `linked.lean`, which both compile, over the same text of the rules.  

Of its types with cases a world is asked that they are as links.lean or patterns.lean states them (`World.Listed`), and not that the rules make them so: a type with its recursor's type and rules as terms, and `Links.Right` or `Pattern.Right`, what it says and how far it may be taken apart.  
`LicensedBlock` gives `Links.Right`, by reading, and of `Pattern.Right` how far; that the types of fields are typed where nothing is declared is asked besides. The recursor's type it cannot give for every block: `Unwound` lets a block be made plain with types added that no case asks for, and then its recursor has more to show. `Making.shared` rules such types out where the recursor has the type stated.  

It leaves out, and says so in its premises:  

- a type of one case that holds a value of the type itself. It has no value, and MetaLean does not take it apart into every level where it is a proposition;  
- a header that only computes to a level: it must be written as one;  
- of the types with parameters those whose fields name other types, those of one case that hold what lies above them, where a field may be taken out of a proof, those with a recursor that takes each proof for the one case, and those whose value of the type itself is not the last field, or not the only one;  
- the int's cases, the shortcuts and the quotients.  

## A premise that is missing  

`World.Became.literals` does not ask that the world it leaves is settled, as `declares`, `promises`, `block`, `quotients`, `counts` and `signs` do of theirs. It asks of the type of the texts that it is a postulate in `Sort 1`, and not that it has no level parameters.  
With one, a text has the type `Text` given no levels, which itself has no type. No falsehood is known to follow: every step after it but `binds` asks for a settled world and so refuses. `World.Came.linked` asks instead that the world it speaks of is settled; `declared.levels = []` at `literals` would do as well.  

## The three derivations of a falsehood are refused  

Each used a step that now asks for more. By reading, but for the second:  

- A type without a case as the type of the texts: `literals` asks that the type has no block.  
- The type of the quotients given a value: `declares` puts itself only in the place of what waits, and `World.Came.quotient_kept` says that the quotients never wait.  
- A shortcut bound by laws only promised: `binds` asks that no promise waits.  

## Postulates that suppose nothing  

`World.Vouched` (grounded.lean) is wider than `World.Supposes_nothing`: a postulate may have a value beside the world, of its own type by the rules, and is then read as that value. The value may name other postulates that have one, in an order without circles.  
The value is judged where the other postulates are still opaque. So `T: Type` with `f: int → T` is not vouched for: no value of `T` can be written there, though one could once `T` is read as its value. It would take a world in which each postulate is given its value, and that what is typed stays typed there.  
The compiler's own test does not find one there either. `known_value` in `wax/core/analyze/terms.wax` makes a value of cases and of functions giving them, so by reading it names the type's own names, a case of that type and cases for its fields, and no circle can arise from one that is declared before.  
That it finds only values the rules type, and that each unnamed assumption passed this test or is an opaque type word, is read, not proven.  

## What a constant must do to stand  

`Stands` (standing.lean) says it of MetaLean's equality alone. What is left of the goal theorem is to show it for each step of `World.Became`:  

- it has its declared type, and equals its value where it computes to one;  
- a recursor computes at each case to its rule; where it takes each proof for the one case, its type lies in Prop;  
- a type of one case and no index: its fields compute, have the types the case gives them, and make up each value of a plain one that is no proof;  
- a count is as many successors of zero; a text has the type of the texts;  
- the functions on texts, quotients and counts compute as the rules say;  
- a field is read as MetaLean's of its place, or as nothing. MetaLean's names no type, and need not: what is equal has the same fields, whatever type they are said to be of.  

`consistent_alone` and `consistent_linked` are two instances, so the conditions are not void: every constant of such a world stands.  

Two conditions of `sound.lean` are about the rules themselves:  

- `Becomes.only` may give the case any arguments of the right type, constants included that the term never comes to. So where a recursor has K, either all constants of the world stand, or its case takes no arguments (`Takes`). For an equality, whose case takes two, an order of the constants by what names what is not enough in a world with promises.  
- `Becomes.expanded` asks for a level that is not Prop's, judged with variables the value may not reach; `only`, `field` and `fieldless` ask that these be reached (`Within`), and it does not. `Single.Stands.ranks` asks of the type instead that no judgement gives it another level. A type without parameters whose header is written as a level has this (`Typed.level_is` in still.lean); for one with parameters it is not proven.  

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
- `Exists`. MetaLean takes no field out of a value of a proposition that holds what lies above it, whatever the field. Wax lets a field be taken where it is a proof, so for `Exists: (A: Sort u) → (A → Prop) → Prop` the first one at `A: Prop`, by reading. An expression of MetaLean for that field would need `A`, which the value alone does not name. The `Exists` of `lib/logic.wax` is over `Type` alone and stands: its first field is no proof, and the type of the second names the first, so the rules take neither (`Shape.Hidden`).  
- Recursive or indexed propositions of one case with fields: MetaLean has no elimination of them into every level, wax does.  

## The way the model goes  

- `reading.lean`: a term is read as an expression of MetaLean. A free variable is read as whatever is given for it, so the hypotheses need no order; only what a term reaches must have its type there.  
- `standing.lean`: what a constant brings with it, and what it means that it stands.  
- `sound.lean`: `Typed` gives a typing, `Becomes` of a typed term an equality at its type, `Equal` of two typed terms an equality at the type of the first. Pi's injectivity and unique types are MetaLean's.  
- `grounded.lean`: some constants are the ground, and each other one is read as the reading of its value, opaque or not. What joins or compares texts is read as a function of MetaLean given for it. The order is that of what names what, which has no circle, not the order of the declarations:  
  so a name may be promised first and get its value later, and what is only supposed meanwhile is of no concern. A world stands once its ground does.  
- `consistent.lean`: declarations alone, where the ground is empty and nothing is added to MetaLean's environment.  
- `chains.lean`: the types of MetaLean whose cases hold nothing or one value of the type, their recursor as a function, and an environment that declares as many as are asked for, each under a head of its own.  
- `applied.lean`: closed functions of MetaLean, and what they are once given what they take.  
- `templates.lean`: the types of MetaLean with parameters, as `And`, `Or`, `Exists`, a pair or a list.  
- `patterns.lean`, `patterns_read.lean`, `patterns_stand.lean`: the same types as wax declares them, and that each of their constants stands.  
- `texts.lean`: the type of the texts among them, with a case for the empty text and one for each letter before a text, and what joins and compares two as folds of the first.  
- `links.lean`, `links_stand.lean`: the types without parameters as wax declares them, and that they stand.  
- `chained.lean`: worlds with both kinds of types as ground, and the environment of MetaLean that declares them all.  
- `linked.lean`, `came_linked.lean`: what such a world keeps of the steps it came by, and that `World.Came` gives it.  

Not shown to stand: types with indices, containers or cases that hold anything else, those with parameters named above, the int's cases, the shortcuts, the quotients.  
Where a type names others declared before, MetaLean's environment has to grow with each block, and MetaLean wants the recursive fields of a case last, where wax takes them in any order.  
The step for types with cases is not among the rules taken: `Inducted` rests on `familyKind`, which speaks of the objects of emitted code. A twin of the rules alone needs only what `familyKind` calls `fits`, as read: that a type and each of its cases is `Solid`.  
It is needed only to have `World.Listed` from the rules. `World.Came.linked` does without, as nothing it says rests on how a block was let in.  
