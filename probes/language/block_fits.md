# What is left between `LicensedBlock` and `Layer.Fits`

Point 2 of `bridge_brief.md`. Proven: `LicensedBlock.fits` gives `Pattern.Fits` in the world the rules judged the block in, and `Pattern.Right` where the block is `Pattern.Modest`; `LicensedBlock.layer` gives `Layer.Fits` where the world before the layer has all that world had; `Making.Licenses.facts_are` gives the recursors as they are stated. What each asks beside the rules is in `RESULTS.md`.

## A world before that has less

`World.Laid` asks `Pattern.Fits` of the world that has only the types and values before the layer. The world the rules judged in may have more: what is only supposed, the quotients, what works on texts, a promise that is kept later. What is missing is that a judgement holds in a world with less where all it speaks of is there. Induction on the judgement does not give it: `Becomes.only` gives the one case any arguments of the right type, constants included that no term names.

1. By the model: `World.Grew.typed` (promised.lean) types each constant of the larger world in an environment of MetaLean where every type has a value, over the layers before as ground; `Built.lowers` (normal_forms.lean) takes a typing down to the environment that declares only what its terms name. The typings of `Pattern.Fits` are of closed terms, and `Pattern.Fits.right` (patterns_stand.lean) reads them by `Typed.stood` and `Term.Ranked.stood` alone, so these two are what is to be stated anew: in the place of `all`, that every constant of the world stands, that a judgement whose term and type name the layers before is one of MetaLean's there. The ground is built in `consistent_world` (world_consistent.lean) for all layers, and is to be built for the first so many.
   It does not reach every block. A quotient stands at levels without parameters alone (`Parting.all_stand`), and a type with level parameters is declared in MetaLean once for all levels, so its typings are needed at its own. So this is for a block judged before the quotients came, or one without level parameters.
2. By the rules: a derivation that uses `only` with some arguments has one with the parameters of the type itself in their place. This needs that two types of a block which are equal are at equal parameters, which is not proven of wax's rules by themselves.

The first is shorter: that type constructors are injective is MetaLean's. Only the second reaches a block with level parameters that is let in after the quotients.

## `Inducted` to `Making.For`

`Making.Of` (licensed_block.lean) says which making a block's recursors come from: with no container, the types and cases as constants are `sharing_from`'s. That this is `Making.For`, and the order of `CaseFound.recursive`, is to be read off `BindersMade` and the check of a case.
