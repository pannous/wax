/- Declarations noted one after the other, as those of a block are. Nothing here speaks of the program. -/
import dependence
namespace Language.Kernel

/-- Ids noted one after the other, each with a dependence that is told of what it is given for. -/
inductive Rests.Notes {α : Type} (says : α → Dependence → Prop) (kept : Rests) : List (Int × α) → Rests → Prop
  | none : Rests.Notes says kept [] kept
  | next {added : List (Int × α)} {id : Int} {what : α} {one : Dependence} {now after : Rests} : Rests.Notes says kept added now → says what one → now.Noted id one after → Rests.Notes says kept (added ++ [(id, what)]) after

end Language.Kernel
