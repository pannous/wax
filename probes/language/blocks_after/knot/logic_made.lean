/- What equality's laws and truth's come in by: the kernel's own makers of them, run from an environment that stands, leave one that stands, in a world where each new declaration is licensed. -/
import typings
import typed_sound
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {s : Setting} {globals : List (String × Value)} {objects : List Object} {world : Host.World} {after : State} {value : Value} {key : String}

/-- A typed function of the environment that ends leaves the environment standing, in a world that came of the first by licensed steps. -/
theorem made_on {gives : Ty} (signed : Signed key ⟨[], [.atom "Environment"], .plain gives⟩) (fine : Fine environment_ground s [] globals objects) (runs : Runs exported ⟨[], globals, objects, world⟩ key [.object s.r.record] after (.value value)) :
    ∃ next : Setting, s.Grows next ∧ s.world.Became s.all (fun _ => False) next.world next.all (fun _ => False) ∧ Upright next.world next.r (fun _ => False) next.all after ∧ Fine environment_ground next [] after.globals after.objects := by
  obtain ⟨-, depth, function, last, ending, known_, long, ran, called_, rfl⟩ := runs
  obtain ⟨function', known', -, answers⟩ := kept_promise environment_typed signed depth
  cases known_.symm.trans known'
  have kept := answers s [] [] [.object s.r.record] globals objects world fine (by simp [List.lookup]) (.cons (.atom .environment) .nil)
  rw [List.nil_append, ran] at kept
  obtain ⟨last_locals, globals', objects', world'⟩ := last
  have left : Left environment_ground s [] objects ⟨last_locals, globals', objects', world'⟩ (.plain gives) value := by cases ending <;> simp [called] at called_ <;> subst called_ <;> exact kept
  obtain ⟨next, grows, -, fine', -⟩ := left
  exact ⟨next, grows, grows.became, by have := good_upright (world := world') fine'.good; exact this, fine'⟩

/-- Equality and the laws of it. -/
theorem equality_declared_made (fine : Fine environment_ground s [] globals objects) (runs : Runs exported ⟨[], globals, objects, world⟩ (key% "equality_declared (Environment) -> int") [.object s.r.record] after (.value value)) :
    ∃ next : Setting, s.Grows next ∧ s.world.Became s.all (fun _ => False) next.world next.all (fun _ => False) ∧ Upright next.world next.r (fun _ => False) next.all after ∧ Fine environment_ground next [] after.globals after.objects := made_on (gives := .int) (by constructor) fine runs
/-- What is true and false, and the laws of them. -/
theorem logic_declared_made (fine : Fine environment_ground s [] globals objects) (runs : Runs exported ⟨[], globals, objects, world⟩ (key% "logic_declared (Environment) -> ø") [.object s.r.record] after (.value value)) :
    ∃ next : Setting, s.Grows next ∧ s.world.Became s.all (fun _ => False) next.world next.all (fun _ => False) ∧ Upright next.world next.r (fun _ => False) next.all after ∧ Fine environment_ground next [] after.globals after.objects := made_on (gives := .any) (by constructor) fine runs
/-- An environment that stands before any constant of these was asked is one they may be run from. -/
theorem fine_first (h : Upright s.world s.r (fun _ => False) s.all ⟨[], globals, objects, world⟩) (first : ∀ one ∈ globals, one.1 ∈ ground_keys) : Fine environment_ground s [] globals objects :=
  ⟨⟨h.settled, h.counted, h.enrolled, h.equipped, h.kept⟩, fun key of among value is => absurd rfl (kept_beside key of among key (by
    obtain ⟨one, one_in, same⟩ : ∃ one ∈ globals, one.1 = key := by
      clear h first; induction globals with
      | nil => cases is
      | cons one rest ih => by_cases same : key = one.1
                            · exact ⟨one, .head _, same.symm⟩
                            · obtain ⟨other, among, is⟩ := ih (by simpa [List.lookup, show (key == one.1) = false by simpa using same] using is); exact ⟨other, .tail _ among, is⟩
    exact same ▸ first one one_in))⟩
rests_on equality_declared_made
rests_on logic_declared_made
rests_on fine_first
end Language.Kernel
