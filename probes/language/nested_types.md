# What the model needs for a type nested in another, such as a tree with a list of trees

Point 1 of `bridge_brief.md`: how the parts that are proven meet it, and what is left.

## Why the types as they are declared in MetaLean do not do

A constant is read as one expression wherever it stands, so `List(Tree)` in a field of the tree is MetaLean's list at MetaLean's tree. MetaLean lets a type stand there only where the list's parameter is one it calls nestable (`IndArity.nnestables`, `Inductive.inputs`), and the text of a type (`Pattern`) lets a field hold a value of the block itself, and none of a list of such.
A plain copy of the list beside the tree is no way around it: the recursor would then compute at a list written out, but not at one that is a variable, and the rules ask no more than that the list is of that type.

## The parts

1. **Containers.** Proven for types of MetaLean (`itself_stays`, own_types.lean; `Opening`, opened_types.lean): a parameter of a type is nestable where it stands only as the type of a field, or as what a function or an earlier container in a field gives, as in a list of lists, and where no index, no other parameter and no field's type names it otherwise. Such a field is one of MetaLean's positive ones that holds no value of the type itself (`Opening.apart`), for which nothing is shown (`FieldElim.skip`). The words of the type take the parameters in their order, as they do now. What the containers in a field are asked is `Said.Placed`; `Shelves.stands` (containers_example.lean) has a function to a list of lists. Left is that a world finds such parameters by itself: `Text.opening` (openings.lean) finds those that are a field's own type.
2. **The nested type.** Its case holds a `PosField.nested`; the plain block of `Unwound` is a `Branching.Text` as it is now, with the added types after the block's own. What differs is what a type of it is: MetaLean's own type, or the container at its arguments.
3. **The recursors.** What is chosen for a nested field is a `BlockElim`: the motives and premises of the added types. The recursor of an added type is `Eliminator.ofLiftings`, over the container, with the recursor of the block's own types for what is nested. A choice for a container that is nested in another names only containers declared before it, so these are found by the order of declaration. Proven of MetaLean's own terms (`added`, `Eliminates.added`, nested_recursors.lean) for any choice MetaLean lets be made, and carried through for a tree with a list of trees (nested_example.lean). MetaLean gives a premise of an added type each field with what is shown of it beside it, as it does for the types' own: what turns such a premise (`turned`, own_types.lean) is to serve these too. Left is to state it of the types' text, with wax's order of what a premise takes.
4. **What is asked of a realisation.** Proven, and the ground for the other three: `Realised` (realised.lean) is what stands for the types of a block, `Realised.Stands` what is asked of it, and the words, the shared binders, the rules and `recursor_given` are of any such. `Pattern.all_stand` and the worlds rest on it alone, so a container and a nested block need only an instance each, beside `itself_stays` (own_types.lean) for MetaLean's own types.

What the instances have to show:

- **A container.** Proven: `itself_stays` (own_types.lean) is of types with an `Opening`, which says which parameters are nestable. MetaLean lets fields of a nestable parameter be taken of a value and make it up, so pairs lose nothing. It numbers them after the plain ones: so a parameter of a type of one case stays a plain one where a field of it stands before a plain field, as the first of a pair whose second field is of another type. Every world opens each parameter that is a field's own type and may be opened (`Text.opening`, openings.lean; `World.Linked.placed`), and `Pattern.Opens` (opened_patterns.lean) says of the terms of a type which these are.
- **A nested block.** The plain block's text is `Branching.Text` as it is; the word of an added type is the container's at its arguments, that of its cases the container's cases, and `kind_inj` holds as each argument names the block at its parameters: only for added types a case asks for.

## Added types no case asks for

`Unwound` only says that an added type is a container at arguments over the block's parameters, copied. One is asked for where a case of the block's own types, or of an added type that is asked for, holds it. The recursor of a block with others has a motive and premises that no value uses, and is still sound where the container is one the world has; `Making.shared` tells the two apart, as the recursor's type is stated.
Leaving out exactly the others is a condition on `found`: each added type is reached from the block's own by fields that hold one.

## In what order the instance of a nested block is to be shown

By reading own_types.lean and realised.lean; none of this is proven.

1. **`Realised.Made` first, for the added types from their containers.** The word of an added type and of its cases is the container's at its arguments, so each part of `Realised.Made` is the container's own, once what a case is given fits there exactly where it fits here. That is one lemma, and where the work is: a field of the container that is of an opened parameter is one of the values of the block's own types here (`holds`), and a field of another type there (`fields`). `Text.lying` gives the type of a place whichever of the two it is, so the lemma is to be stated of it, place by place, and not of `Fits`.
2. **`Realised.Made` for the block's own types.** `itself` takes the types of the text to be those of MetaLean's block, one for one. A nested block has fewer there than its text, and a place of a case that holds an added type is a `PosField.nested`. So `Opening.Positive` needs a third kind of place beside a given one and one of the types itself, and `own_kind` and `own_made` are read for the own types alone.
3. **`taken` for both at once.** That of an added type cannot be had from the container's `taken`: `chosen` shows nothing of a field of an opened parameter, and here the tree's recursor is to be shown of it. It is `Eliminates.added`, with one choice for each added type, by the order in which the containers are declared. `turned` has to give the premises of the added types their fields in wax's order too.
4. **`parts` last.** They ask nothing new of an added type that is a container of one case without indices: what is taken of its value is taken by the container's own numbers.
