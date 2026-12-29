/- Worlds of declarations let in one by one, without a type with cases. -/
import rules_taken
namespace Language.Kernel
/-- A world as declarations let in one by one make it, some of them promised first: the steps `declares` and `promises` of `World.Became` from the empty world, word for word, and no other step. -/
inductive World.CameAlone : World → Dependences → (Int → Prop) → Prop
  | same : World.CameAlone World.empty (fun _ => none) fun _ => False
  | declares {world : World} {all : Dependences} {waits : Int → Prop} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} : World.CameAlone world all waits → world.Free id declared → (world.declared id ≠ none → waits id) → declared.kind.By law offered → Licensed world .none declared law offered →
      (∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) → (world.with id declared).Settled → World.CameAlone (world.with id declared) (all.with id ⟨Uses (declared.type :: offered.toList), own⟩) fun other => waits other ∧ other ≠ id
  | promises {world : World} {all : Dependences} {waits : Int → Prop} {id : Int} {declared : Declared} : World.CameAlone world all waits → world.Free id declared → (world.declared id ≠ none → waits id) → declared.kind = .postulate → Licensed world .none declared false none →
      (∀ used, declared.type.uses used → ¬ all.Reaches used id) → (world.with id declared).Settled → World.CameAlone (world.with id declared) (all.with id ⟨Uses [declared.type], True⟩) fun other => waits other ∨ other = id
end Language.Kernel
