# What is left of `Pattern.Fits` and `Pattern.Right` from `LicensedBlock`

Point 2 of `bridge_brief.md`. Proven (`licensed_fields.lean`): `Fits.params`, `Fits.indices`, `Fits.fields` and `Right.below`; `licensed_patterns.lean` has how far a block is taken apart. The tools are in `closed_rows.lean`: `InRow` (variables in a row), `InRow.function` (put back under their binders), `InRow.ranked` (each type of a row is of some level).

## `Fits.arms`, with `Right.arms_below`

The type of a value of the block's own types is typed whole by `Frame.Case.ends`, at a level no higher than the block's. `ranked` takes a function type of the whole row and a last term without variables; here only the tail is typed, and it ends in the variable of a type of the block. So:

1. The type's variable stands first in the row, its header closed: `Term.unnamed` is the case so written, and `unnamed_given` turns it back.
2. `ranked` is to start at any place of the row, and to give the last term's typing besides.
3. A row is to be made longer with a variable that is new: `h.only` of the row's variables, with one more. The variables of the arms are had so.
4. The levels: that of `pi` is the `imax` of the two, so from `imax r₁ (imax r₂ … l) ≤ l` each `imax rᵢ l ≤ l`, at `l = 0` too.

Mind: the rules do not say that a field's variable is none of the types' variables (`Frame.Case.ends` has only the parameters' and the fields' apart). It follows for the one type the value is of, as `Opens.binder` asks that the variable is none that what follows reaches. So the row takes that one type and not all.

## `Fits.aims` and `Fits.targets`

`Pattern.Aimed` asks for a function of the header, given the parameters and the indices. Its last variable is the type's own: `(Term.free key).applied …` is typed as the case is written, so the type's variable stands last in the row this time, as its header names nothing. That its type is the level as it is written follows from `Typed.spent`, as the header ends in it.
For the targets it is the last term of the whole case, typed by `Frame.Case.lies`; the block's own values stand before it, are named by nothing, and are left out by `Typed.alone`.

## `Fits.names`

`Typed.uses` (rooted.lean) gives it for each part that is typed.

## `Pattern.Levelled`

`Fits.fields` asks for a type as it is written, and the rules find one that may be a level only once computed (`Pattern.levelled_fails`). Either the blocks where it does stay left out, or `Fits.fields` is weakened to a type that computes to a level; `Fits.right` (patterns_stand.lean) would take that by `Becomes.sound`.

## `Layer.Fits` in the world before

All this is said in the world the rules judged the block in, and `World.Laid` asks it of the world that has only what stands before. A judgement holds there where what it speaks of is there; `Becomes.only` may speak of more than the terms name.
