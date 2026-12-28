/- What a run of `count_declared` and of `int_declared` that ends has let in. -/
import ints_declared
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
variable {s : Setting} {globals : List (String × Value)} {objects : List Object} {world : Host.World} {after : State} {value : Value}

/-- The counts: a run that ends lets them in by steps the rules license, and the environment stands in the world they made. -/
theorem count_declared_made (fine : Fine environment_ground s [] globals objects) (uncounted : s.world.counting = none) (none_ : s.r.counts = []) (runs : Runs exported ⟨[], globals, objects, world⟩ (key% "count_declared (Environment) -> int") [.object s.r.record] after (.value value)) :
    ∃ next : Setting, s.Grows next ∧ s.world.Became s.all (fun _ => False) next.world next.all (fun _ => False) ∧ Upright next.world next.r (fun _ => False) next.all after ∧ Fine environment_ground next [] after.globals after.objects := by
  have locals_is : after.locals = [] := by obtain ⟨-, _, _, _, _, -, -, -, -, rfl⟩ := runs; rfl
  obtain ⟨next, goes⟩ := Calls.finished (fun depth => count_declared_goes depth (state := ⟨[], globals, objects, world⟩) fine uncounted none_) runs
  obtain ⟨locals, globals', objects', world'⟩ := after
  cases locals_is
  exact ⟨next, goes.grows, goes.grows.became, by have := good_upright (world := world') goes.fine.good; exact this, goes.fine⟩
/-- The ints: a run that ends lets them in by steps the rules license, and the environment stands in the world they made. -/
theorem int_declared_made (fine : Fine environment_ground s [] globals objects) (unsigned : s.world.signs = none) (runs : Runs exported ⟨[], globals, objects, world⟩ (key% "int_declared (Environment) -> int") [.object s.r.record] after (.value value)) :
    ∃ next : Setting, s.Follows next ∧ s.world.Became s.all (fun _ => False) next.world next.all (fun _ => False) ∧ Upright next.world next.r (fun _ => False) next.all after ∧ Fine environment_ground next [] after.globals after.objects := by
  have locals_is : after.locals = [] := by obtain ⟨-, _, _, _, _, -, -, -, -, rfl⟩ := runs; rfl
  obtain ⟨next, goes⟩ := Calls.finished (fun depth => int_declared_goes depth (state := ⟨[], globals, objects, world⟩) fine unsigned) runs
  obtain ⟨locals, globals', objects', world'⟩ := after
  cases locals_is
  exact ⟨next, goes.follows, goes.became, by have := good_upright (world := world') goes.fine.good; exact this, goes.fine⟩
rests_on count_declared_made
rests_on int_declared_made
end Language.Kernel
