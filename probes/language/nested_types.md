# What the model needs for a type nested in another, such as a tree with a list of trees

Point 2 of `bridge_brief.md`. Nothing here is proven; it says how the parts that are proven meet it.

## Why the types as they are declared in MetaLean do not do

A constant is read as one expression wherever it stands, so `List(Tree)` in a field of the tree is MetaLean's list at MetaLean's tree. MetaLean lets a type stand there only where the list's parameter is one it calls nestable (`IndArity.nnestables`, `Inductive.inputs`), and `Branching.sig` declares every type with none.
A plain copy of the list beside the tree is no way around it: the recursor would then compute at a list written out, but not at one that is a variable, and the rules ask no more than that the list is of that type.

## The parts

1. **Containers.** A parameter of a type is nestable where it stands only as the type of a field, or as what a function or an earlier container in a field gives, and where no index, no other parameter and no field's type names it otherwise. `Branching` gets, beside its parameters, which of them are so; such a field is then one of MetaLean's positive ones, for which nothing is shown (`FieldElim.skip`). The words of the type take the parameters in their order, as they do now.
2. **The nested type.** Its case holds a `PosField.nested`; the plain block of `Unwound` is a `Branching.Text` as it is now, with the added types after the block's own. What differs is what a type of it is: MetaLean's own type, or the container at its arguments.
3. **The recursors.** What is chosen for a nested field is a `BlockElim`: the motives and premises of the added types. The recursor of an added type is `Eliminator.ofLiftings`, over the container, with the recursor of the block's own types for what is nested. A choice for a container that is nested in another names only containers declared before it, so these are found by the order of declaration.
4. **What is asked of a realisation.** From `Branching.type_word` on, `branches.lean` uses of MetaLean's type only that `kind`, `made` and `taken` are natural, have their types, keep what is equal, compute at each case, and that two equal types have equal parameters and indices. With these as one structure, the words, the shared binders, the rules and `recursor_given` serve both.

## Added types no case asks for

`Unwound` only says that an added type is a container at arguments over the block's parameters, copied. One is asked for where a case of the block's own types, or of an added type that is asked for, holds it. The recursor of a block with others has a motive and premises that no value uses, and is still sound where the container is one the world has; `Making.shared` tells the two apart, as the recursor's type is stated.
Leaving out exactly the others is a condition on `found`: each added type is reached from the block's own by fields that hold one.
