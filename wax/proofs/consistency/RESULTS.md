# Do the kernel's rules prove a falsehood?  

Definitions, laws, opaque values, promises kept later, types whose cases hold values of others, of the type itself and functions giving these, such as `And`, `Or`, `Exists`, a pair, a list, a tree, one with a branch for each count, a list of so many, a record of lists or an int of two counts, types declared together, such as a tree and its forests or even and odd counts, the equality all laws are stated with, the quotients, texts, the counts' literals and wax's own functions on counts computed at once prove none. No derivation of a falsehood is known for the rest, and no proof that there is none.  

| Theorem | In plain words | Axioms |  
|---|---|---|  
| `consistent_world` (world_consistent.lean) | In a world of declarations let in one after the other, some in the place of a promise, with types without parameters or indices whose cases hold nothing or one value of the type itself, types with parameters and indices, alone or declared together, whose cases hold values of these types, functions giving them, and values of others, in any order, these named by what is declared before, types with cases, definitions, laws and opaque values, as `World.Laid` lists them, equalities, the quotients over one of these, the texts with what joins and compares them, and the counts with their literals, no term is a proof of `∀ A: Prop, A`, once a value of its type vouches for whatever is only supposed, and nothing comes back to itself by what declarations and these values name; nor is one where functions are computed at once besides, each of which computes to the same once every opaque value is opened (`World.Computed`) | `propext`, `Classical.choice`, `Quot.sound`, `Cardinal.exists_inaccessibles` |  
| `consistent_world_plain` (world_consistent.lean) | The same where nothing is only supposed | the same four |  
| `World.Came.linked` (came_linked.lean) | A settled world that came by the rules, its quotients included, is as `consistent_world_plain` asks but for the functions computed at once, where its types with cases are such types, the equality listed as such, as links.lean, parametric.lean and equated.lean state them with their recursors. So such a world that supposes nothing and computes no function at once proves no falsehood | `propext`, `Classical.choice`, `Quot.sound`, and `consistent_world_plain` the same four |  
| `World.Grew.typed` (promised.lean) | Where every type has a value, each constant of a world that came so has its type, whatever promises were kept later, and whatever was given to the case that a recursor takes each proof for | `propext`, `Classical.choice`, `Quot.sound` |  
| `Built.lowers` (normal_forms.lean) | What terms of wax are read as has a type in its own environment of MetaLean once it has one in a larger one, whatever more is supposed there | the same three |  
| `Equating.all_stand` (equality_stands.lean) | The equality as wax declares it, with one index, its recursor into every level and each proof taken for the one case, stands in every environment of MetaLean that declares `Eq` | the same three |  
| `counted_proves_no_falsehood` (counted_example.lean) | One world with the truths, the counts and their literals, the equality, the quotients over it, a list, a tree, one with its forests, a list of so many, a pair, even and odd counts, a record of a list of counts and a list of pairs of counts, `Acc` taken apart into propositions, a tree with a branch for each value of a type and one with a branch for each count, a type without a value, that two values of whatever types are one, an int whose two cases hold a count each, and a type whose field names a definition | the same four |  
| `worded_proves_no_falsehood` (vouched_example.lean) | One such world: `T: Type`, for which `Prop` vouches | the same four |  
| `Typed.sound`, with `Becomes.sound` and `Equal.sound` (sound.lean) | Every rule of the kernel, those of recursors, projections, eta, K, counts, shortcuts, quotients and texts too, holds in MetaLean in each world whose constants stand there: a typing is a typing, what computes to something is equal to it, what is equal is equal | `propext`, `Classical.choice`, `Quot.sound` |  
| `Quotiented.lifted_given`, `Quotiented.induced_given` (quotients.lean) | At each level known to be Prop's or above it, what stands for a quotient, its made values and the two functions out of it have the types wax gives them and compute at each made value: above Prop MetaLean's quotient, at Prop the proposition itself | the same three |  
| `Parting.all_stand` (quotients_stand.lean) | The quotients as wax declares them, over any equality, stand in every environment of MetaLean that declares its own over that equality, at levels given without parameters | the same three |  
| `World.Linked.placed_divided` (moved.lean) | An environment of MetaLean without axioms of its own declares all these types and the quotients over their equality | the same three |  
| `Branching.itself_stays` (own_types.lean), with `Branching.recursor_given`, `Branching.eta_cased` (realised.lean) | In MetaLean, types with parameters and indices, one or several declared together, whose cases hold values of types over these and values of any of them, or functions giving such, as many of each and in any order, are declared; each type, its cases and its recursor as functions of all they take have the types wax gives such words, and the recursor, which takes what is to be shown of each of the types, and at a case what is shown of its values of them after all it holds, for a function what is shown of all it gives, computes at each case as wax's rule does; where one has no index and one case, what is taken of the case is what it was given; and where that holds no value of the type, a value is no more than its fields. So it is where parameters of theirs may hold values of the type they are given to, as a list's may in a field of a tree (`Opening`): where each such parameter is a type, stands only as the type of a field, or as what a function or an earlier container in the type of a field gives or holds, and neither an index nor another parameter nor another field names it; what is shown of a value of such a field is the value itself | `propext`, `Classical.choice`, `Quot.sound` |  
| `Branching.recursor_given` (realised.lean) | Of whatever stands for such types (`Realised.Stands`), be it a type of MetaLean's own or not, the recursor as a function of all it takes computes at each case as wax's rule does. Asked is that each type, each case and each value taken apart is the same where it is given the same, that two types which are one are given the same, that a value taken apart computes at each case, and that what is taken of a value of one case makes it up | `propext`, `Classical.choice`, `Quot.sound` |  
| `Branching.Text.opening_said` (openings.lean) | In each such type all parameters that may be opened are opened together, and so it is well said: those that are types, stand only as the types of fields, and are named by nothing else, nor is a field of theirs; but where values are taken of the one case, only those whose fields stand last in it, so that these are numbered as they stand | the same three |  
| `Pattern.Opens.freed` (opened_patterns.lean), with `list_opens`, `tree_opens`, `pair_opens` | Whether a parameter is such a one is read off the type as wax writes it; a list's, a tree's and both of a pair's are | the same three |  
| `Opening.Said.block_right` (opened_types.lean) | MetaLean may declare such types, with such parameters or without, wherever what they say is well said, the containers in their fields among it | `propext`, `Classical.choice`, `Quot.sound` |  
| `Shelves.stands` (containers_example.lean) | A container whose one case holds, for each value of a type, a list of lists of what the container is of, is such a type with that parameter opened: it is declared after any others that have the list among them, and stands there and in each larger environment | the same three |  
| `Eliminates.added` (nested_recursors.lean), with `Eliminates.computes`, `Eliminates.taken` | In MetaLean, where a type's cases hold values of it within another type, as a tree's do in a list, what takes these apart is chosen with the field; it is well said wherever the type's own recursor is, for whatever containers, one within another too, takes each value of the container, a variable as well, and computes at each case of it: this is what the recursor of the type added for the container is to be read as | the same three |  
| `Forest.tree_computes`, `Forest.row_computes_none`, `Forest.row_computes_more`, `Forest.declared` (nested_example.lean) | A tree whose one case holds a list of trees, and that list, are declared after any others; the recursors of the two compute at a node, at no trees and at a tree before others to what shows it there, each asking the other | the same three |  
| `dropped` (dropped.lean) | Two terms that are the same where more variables stand are the same without them, wherever these stand | the same three |  
| `Links.all_stand` (links_stand.lean) | Such a type, its cases and its recursor stand in every environment of MetaLean that declares it; so does the count type with its numbers | `propext`, `Classical.choice`, `Quot.sound` |  
| `Stands.opened`, `Stands.bound` (shortcuts.lean) | A world stands in MetaLean with each opaque value opened once it does without; and where each function computed at once reaches what it gives by the other rules, opaque values opened, it stands once it does without computing at once | the same three |  
| `kept_seven_by_three` (counted_example.lean) | A function taken out of an opaque pair is such a one: seven by three is two once the pair is opened | the same three |  
| `Counts.In.computed` (counts_computed.lean) | So it is for the functions wax computes at once, defined as `wax/kernel/counting.wax` defines them: sum, difference, product, power, whether two counts are equal or one at most the other, quotient, remainder and the int between two counts, on any two counts | the same three |  
| `functions_in` (counted_example.lean) | The recursors those functions are defined by are the ones of that world's counts and truths | the same three |  
| `World.Linked.placed` (moved.lean) | An environment of MetaLean without axioms of its own declares all these types one after the other, each with every parameter opened that may be, the fields of each read by the words of what stands before it, a definition, a law or an opaque value as its value | the same three |  
| `World.Linked.grounded` (chained.lean) | Each constant of these types and each such value stands there: a value once what lets it in does | the same three |  
| `tally_fits`, `tallied_right`, `tallied_fits` (counted_example.lean) | A name for the lists of counts, and a type whose field has that name as its type, are let in so | the same three |  
| `Pattern.all_stand` (patterns_stand.lean) | Types, one or several declared together, with parameters or without, each at indices or without, whose cases hold values of types over the parameters and the fields before, which may name what is declared before them, and values of any of the types themselves at whatever indices, or functions giving them whose arguments name none of the types, as many of each and in any order, stand with their cases, their recursors and their fields in every environment of MetaLean that declares them | `propext`, `Classical.choice`, `Quot.sound` |  
| `both_right`, `either_right`, `some_of_right`, `list_right`, `tree_right`, `pair_right`, each with its `_fits` (patterns_example.lean) | `And`, `Or`, `Exists` as `lib/logic.wax` has it, a list, a tree and a pair are such types, in whatever world they are let in; the recursor of `And` and what a list's and a tree's compute to are written out | the same three |  
| `rose_right`, `rose_fits`, `rose_next` (patterns_example.lean) | A tree that holds a value and a forest, and a forest that is none or a tree before a forest, declared together, are such types in whatever world they are let in; what the tree's recursor computes to asks the forest's | the same three |  
| `twigs_right`, `twigs_fits` (patterns_example.lean) | So is a tree of nothing but trees, a leaf or two of them, without parameters | the same three |  
| `founded_right`, `founded_fits`, `founded_next` (patterns_example.lean) | `Acc`, that all that stands before a value stands so too, is such a type in whatever world it is let in, taken apart into propositions; its recursor asks at its case what is shown of each value before, as a function of that value and of the proof that it is before | the same three |  
| `spread_right`, `spread_fits` (patterns_example.lean) | So is a tree with a value at each branching and a branch for each value of a type that this value names, taken apart into every level | the same three |  
| `fan_right`, `fan_fits` (counted_example.lean) | So is a tree with a branch for each count where the counts are declared | the same three |  
| `endless_right`, `endless_fits` (patterns_example.lean) | So is a type whose only case holds one value of it and nothing else, which has no value | the same three |  
| `alike_right`, `alike_fits`, `alike_one` (patterns_example.lean) | So is that two values are one, of whatever types, a proposition with two indices, the second over the first; its recursor goes into every level and takes each proof for the one case | the same three |  
| `parity_right`, `parity_fits` (counted_example.lean) | `Even` and `Odd: count → Prop`, each case after zero naming the other, are such types where the counts are declared | the same three |  
| `row_right`, `row_fits` (counted_example.lean) | A list of so many, `Row(T): count → Type` with a case at zero and one at the count after, is such a type where the counts are declared | the same three |  
| `Written.settled` (written.lean) | A world written out as a list is settled where a computation says so | the same three |  
| `Chain.joining_computes`, `Chain.comparing_computes` (texts.lean) | The texts as a type of MetaLean with a case for each letter: joining and comparing are functions of it that compute, on any two texts written out, as they do on the texts | `propext`, `Classical.choice`, `Quot.sound` |  
| `LicensedBlock.links_right` (licensed_links.lean) | A type without parameters whose cases hold nothing or one value of it, let in as the rules ask, is taken apart no further than `Links.Right` allows, once its level parameters and its ids are given once each and it names no others, unless its only case holds a value of it | `propext`, `Quot.sound` |  
| `LicensedBlock.pattern_far` (licensed_patterns.lean) | Types with parameters and indices, one or several declared together, let in as the rules ask in a world whose zero and successor are constants, and whose ids are given once each: each proof is taken for the one case only of one proposition whose one case holds nothing; a value is no more than its fields only of one type without indices whose one case holds no value of it; and into every level go only types that never lie in Prop, one without a case, and one of one case each of whose fields is a proof or an index. It rests on this: whatever computes from a type that ends in one of the block's still ends in it, so the rules find each value of the block's types that a case holds (`LicensedBlock.pattern_found`) | `propext`, `Classical.choice`, `Quot.sound` |  
| `Pattern.written_writes` (licensed_patterns.lean) | Each block of such types is written as the rules read it: every case over variables for the block's types, which is what it is declared as once these are the types | `propext`, `Classical.choice`, `Quot.sound` |  
| `World.Came.quotient_kept` (came_promises.lean) | What was not declared when the quotients came is no promise, so no step gives it a value later | `propext` |  

`Cardinal.exists_inaccessibles` is MetaLean's one axiom: there are enough inaccessible cardinals to model the levels.  

`lake build` in this folder checks all but the two of `World.Came` and those of `LicensedBlock`, in the cloud; `test/wax/test_checker_proof.sh` checks those beside the rules themselves.  
`take_rules.py --check` says whether `rules_taken.lean` is the text of the rules, and that test asks it.  

`World.Came` is stated in the rules, which Lean 4.34.1 compiles, and MetaLean needs Lean 4.38. So `World.Came.linked` and `consistent_world_plain` are never in one file: that the two together say it of `World.Came` is read. They are apart only by the Lean that checks them. What the first gives and the second takes is `linked.lean`, which both compile, over the same text of the rules.  

Of its types with cases a world is asked that they are as links.lean, parametric.lean or equated.lean states them (`World.Listed`), and not that the rules make them so: a type with its recursor's type and rules as terms, and `Links.Right` or `Pattern.Right`, what it says and how far it may be taken apart.  
`LicensedBlock` gives `Links.Right` (`LicensedBlock.links_right`), and of `Pattern.Right` how far (`LicensedBlock.pattern_far`), but for the blocks left out below; that no field lies above its type is by reading, and that the types of the fields, and the values these name, are typed where only the types with cases and the values before them are declared (`Layer.Fits`) is asked besides. The recursor's type it cannot give for every block: `Unwound` lets a block be made plain with types added that no case asks for, and then its recursor has more to show. `Making.shared` rules such types out where the recursor has the type stated. The equality's recursor is stated as `Making` makes it, by reading.  

It leaves out, and says so in its premises, these blocks of all that `LicensedBlock` lets in, by reading:  

- one with a case that holds such a value within another type, as a list of trees. `Unwound` makes such a block plain with a type added for each container, and also lets types be added that no case asks for. What the recursor of an added type is to be read as is proven (`Eliminates.added`), not that `Pattern` can say such a block;  
- one that keeps to its form only once computed. The rules count the binders of a header and of a case as they are written, but let the level of a header, the type a case ends in, and a field that holds a value of the block compute to what they are to be. Here they are written so, and a field's type has a level as its type as that is written;  
- a type without indices of one case that holds a value of its own block's types before one of another type. MetaLean numbers the fields of such a case in another order than wax, and what is taken of a value is read by its number and not by its type (`Pattern.parts_at`);  
- one that may be a proposition, is taken apart into every level and whose one case holds a value of the type, or a function giving one, or holds anything and lies at indices, or lies at indices and may lie above Prop too. The rules ask that each field is a proof or an index (`CaseFound.determined`). So `Acc` is taken here with a recursor into propositions, and not with the one into every level, which the rules allow too: MetaLean lets no such type be taken apart so (`Inductive.Subsingleton`);  
- a proposition of one case that holds what lies above it, where a field may be taken out of a proof;  
- one whose fields name, or name something that names, one of the quotients, a function on texts or what is only supposed.  

Not left out: a field whose type, or an index that, names a field holding a value of the block. By reading there is none, as what takes such a value has the type of the block in its own type, and positivity refuses that.  

Of the shortcuts `World.Came.linked` says nothing. `consistent_world` asks that the world without them came so. That the definitions in `counts_computed.lean` are those of `counting.wax` is by reading, and that they are typed is not proven here: a world that has them is asked for that.  

## What is asked beyond the rules, and whether it can fail  

- `World.Listed`: that each block has the form above. It fails for each block left out, and says nothing against them.  
- `Layer.Fits`: that a type's fields are typed in the world that has only the types and values before it. The rules judge them in the world as it was then, which may have more. A derivation there may speak of more than the fields name, by `Becomes.only` alone, which gives the one case any arguments. No type is known whose fields need that.  
- In `World.Came.linked`, that no other type has the form of the equality (`unequal`). A world may declare a second one. It is then to be listed among the equalities.  
- `World.Computed`: that a function computed at once reaches what it gives. `binds` asks that its laws are proven and no more, so it can fail for the rules as they stand: the first of an opaque pair, whose second proves the laws, is stuck at the pair, and is let in. With opaque values opened it does not fail there. In a world that supposes nothing it would then take a closed count that computes to no case; none is known, and that there is none is not proven. Where something is supposed, a function may wait for that.  
- `World.Vouched`: that what is only supposed has a value. It fails for a false assumption, as it must.  

The int's two cases it takes: they are a type like the others, and that the world is told of them changes nothing but what a difference gives.  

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
- the functions on texts, quotients and counts compute as the rules say, at levels given with so many parameters as are asked about;  
- a field is read as MetaLean's of its place, or as nothing. MetaLean's names no type, and need not: what is equal has the same fields, whatever type they are said to be of.  

The worlds of the two examples are instances, so the conditions are not void: every constant of such a world stands.  

Two conditions of `sound.lean` are about the rules themselves:  

- `Becomes.only` may give the case any arguments of the right type, constants included that the term never comes to. So where a recursor takes each proof for its one case, all constants of the world are to stand (`Takes`), those too that only a promise is there for. No order of the constants gives that. `promised.lean` does without one.  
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

## The quotients at Prop  

MetaLean's quotient of a type in `Sort u` lies in `Sort (max 1 u)`, wax's in `Sort u`. The two levels differ at Prop alone.  
wax's rule is right there. A quotient of a proposition is a proposition, and `lift` takes a function out of the proposition into any level. Any two proofs of it are one by definition, so the function gives one value on all of them whether or not the relation relates them: what `respects` shows is had without it, and nothing is lifted that was not there.  
So at Prop the proposition stands for its quotient, a proof for the value made of it, and the function itself for what is lifted. Above Prop MetaLean's quotient stands for it.  
A level such as `u` may be either, and no one expression of MetaLean is right for both. So each way its parameters are given is read by itself: a level without parameters is Prop's or above it (`decided`), and a constant is said to stand at levels with so many parameters (`Stands`), for the quotients at none. A world's falsehood would be typed at levels given so, so that is enough.  
It is not enough for a type with cases one of whose fields names a quotient at a level parameter of its own: MetaLean declares such a type once for all levels.  

## Where MetaLean may not be enough  

- Shortcuts bound to a function whose value gets stuck. The laws of a function are proven, so they hold as propositions; the rule makes `f(3, 4)` and `7` one by definition. Where the function is stuck on an opaque value, that is opened and MetaLean has the equation (`Stands.opened`). A proof it is stuck on is no hindrance where it computes to its case once opened. Where a proven equation is one of no computation, a model in sets would have it; MetaLean's syntax may not.  
- `Exists`. MetaLean takes no field out of a value of a proposition that holds what lies above it, whatever the field. Wax lets a field be taken where it is a proof, so for `Exists: (A: Sort u) → (A → Prop) → Prop` the first one at `A: Prop`, by reading. An expression of MetaLean for that field would need `A`, which the value alone does not name. The `Exists` of `lib/logic.wax` is over `Type` alone and stands: its first field is no proof, and the type of the second names the first, so the rules take neither (`Shape.Hidden`).  
- Recursive or indexed propositions of one case with fields: MetaLean has no elimination of them into every level, wax does.  

## The way the model goes  

- `reading.lean`: a term is read as an expression of MetaLean. A free variable is read as whatever is given for it, so the hypotheses need no order; only what a term reaches must have its type there.  
- `standing.lean`: what a constant brings with it, and what it means that it stands.  
- `sound.lean`: `Typed` gives a typing, `Becomes` of a typed term an equality at its type, `Equal` of two typed terms an equality at the type of the first. Pi's injectivity and unique types are MetaLean's.  
- `grounded.lean`, `narrower.lean`: what a reading rests on, and that what stands in a world stands in one with less.  
- `promised.lean`: the world as it came, one declaration after the other. What keeps a promise was judged while the promise waited, by whatever derivation, so it is typed for whatever value the promise is read as. For that some value is needed before the one that keeps it is known: the theorem is proven in an environment where every type has a value. The order of what names what, which has no circle, then tells what each constant is read as.  
- `normal_forms.lean`: such an environment proves everything, and what is read at the end names nothing of it. MetaLean's normal forms do not change where the environment grows, so what the larger one types of the smaller one's the smaller one types. Two of its proofs are MetaLean's own for a larger context, said of a larger environment.  
- `equals.lean`, `equated.lean`, `equality_stands.lean`: MetaLean's equality as functions, wax's as it is declared, and that it stands. Of a recursor given the case both values are one by the case's own type, so its proof is the case.  
- `quotients.lean`, `quotients_stand.lean`: MetaLean's quotients as functions, with the proposition in their place at Prop, and that wax's stand. A value made with one type and relation is made with the other's where the two quotients are one, as MetaLean tells quotients apart.  
- `chains.lean`: the types of MetaLean whose cases hold nothing or one value of the type, their recursor as a function, and an environment that declares as many as are asked for, each under a head of its own.  
- `applied.lean`: closed functions of MetaLean, and what they are once given what they take.  
- `functions.lean`: a field of MetaLean's that is a function giving a value of the type: MetaLean says it one argument at a time, and here it is said of all it takes at once, with what is shown of it, how it is chosen, and where it is well said.  
- `branches.lean`: what types with cases say, as MetaLean has them: with parameters and indices, alone or declared together, as `And`, `Or`, `Exists`, a pair, a list, a tree, a list of so many or a tree and its forests, and with cases that hold functions giving their values, as `Acc` or a tree with a branch for each count. All of them share what is to be shown of each and what shows it at the cases of all, those of the first type first. MetaLean takes the values of these types last, each with what is shown of it beside it; a premise that takes all where they stand, and what is shown of the type's own at the end, is turned into one of MetaLean's. The indices of such a value name none of the fields that stand after it, so MetaLean's typing of them among all fields holds among those before, and so does that of what a function to such a value takes (`Text.placed_down`, by MetaLean's strengthening).  
- `dropped.lean`: judgements without the variables they do not name, wherever these stand. MetaLean says it of the last variable; that lemma of its own it keeps to itself is called by its name.
- `opened_types.lean`: MetaLean's types with cases. Parameters that may hold values of the type they are given to, which it calls nestable, are given to it apart from the others, and each field that is of one, by itself or as what a function or an earlier container gives, is a positive field, of which nothing is shown.
- `realised.lean`: what may stand for such types (`Realised`): a word for each type, each case and a value taken apart, natural in variables, levels and environments, with what is asked of these where it stands. The types, their cases and their recursor as closed functions are made of these words alone.
- `own_types.lean`: what an environment of MetaLean declares as such types stands for them, there and in each larger one.
- `parametric.lean`, `patterns_read.lean`, `patterns_stand.lean`: the same types as wax declares them, and that each of their constants stands, whatever words what they say is read by.  
- `mapped.lean`, `steady.lean`: each word is the same word in a larger environment, and at other levels what the levels become.  
- `patterns_laid.lean`: words with one type or one value more, and with as many as there are, the fields of each type read by those before it. A definition, a law or an opaque value is read as its value. So a type may name a promise too once it is kept: what keeps it cannot name the type, as nothing comes back to itself, and stands before it in this order.  
- `texts.lean`: the type of the texts among them, with a case for the empty text and one for each letter before a text, and what joins and compares two as folds of the first.  
- `links.lean`, `links_stand.lean`: the types without parameters as wax declares them, and that they stand.  
- `chained.lean`: worlds with all these types and values as ground, and that each constant of the first so many stands once these types are declared.  
- `moved.lean`: the environment of MetaLean that declares them all. The types of a field are typed by the rules of the world that has the types before it alone; each constant of that world stands, so they are typed in MetaLean, and the next type may be declared.  
- `shortcuts.lean`, `counts_computed.lean`: what is computed at once is what the rules reach without that, by opening definitions, taking counts apart and reading them back. This is said of the rules alone, without MetaLean.  
- `world_consistent.lean`: the theorem.  
- `levels_still.lean`, `still.lean`: a level, a variable that stands for a type and a type as it is declared compute to nothing but themselves.  
- `licensed_links.lean`, `licensed_patterns.lean`: what the rules find of a block, and so how far it is taken apart: of a type without parameters, and of types with parameters and indices.  
- `linked.lean`, `came_linked.lean`: what such a world keeps of the steps it came by, and that `World.Came` gives it.  

A world opens only the parameters that are themselves the type of a field (`Text.opening`); where a function or an earlier container gives one, it stands with that parameter not opened, and no type is nested in it.

Not shown to stand: cases that hold anything else, those with fields named above, functions computed at once whose value does not compute.  
`World.Grew` takes the types with cases, and the values they name, as there from the start, and tells of the other declarations alone: the order of the first is that of `World.Laid`, by which each is judged where those before it stand.  
The step for types with cases is not among the rules taken: `Inducted` rests on `familyKind`, which speaks of the objects of emitted code. A twin of the rules alone needs only what `familyKind` calls `fits`, as read: that a type and each of its cases is `Solid`.  
It is needed only to have `World.Listed` from the rules. `World.Came.linked` does without, as nothing it says rests on how a block was let in.  
