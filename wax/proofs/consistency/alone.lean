/- Worlds of declarations let in one by one, without a type with cases. -/
import rules_taken
namespace Language.Kernel
/-- A world as declarations let in one by one make it: the step `declares` of `World.Became` from the empty world, word for word, and no other step. -/
inductive World.CameAlone : World → Dependences → Prop
  | same : World.CameAlone World.empty fun _ => none
  | declares {world : World} {all : Dependences} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} : World.CameAlone world all → world.Free id declared → declared.kind.By law offered → Licensed world .none declared law offered →
      (∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) → (world.with id declared).Settled → World.CameAlone (world.with id declared) (all.with id ⟨Uses (declared.type :: offered.toList), own⟩)
end Language.Kernel
