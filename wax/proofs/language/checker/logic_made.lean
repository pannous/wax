/- What equality's laws and truth's come in by: the kernel's own makers of them, run from an environment that stands, leave one that stands, in a world where each new declaration is licensed. -/
import logic_run
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {s : Setting} {globals : List (String × Value)} {objects : List Object} {world : Host.World} {after : State} {value : Value} {key : String}

/-- What may be called of an environment that stands: the functions that do as their types say, and `logic_declared`, whose last lines are followed by hand. -/
inductive Fulfils : String → List Ty → Ty → Prop
  | typed {key : String} {takes : List Ty} {gives : Ty} : Signed key ⟨[], takes, .plain gives⟩ → Fulfils key takes gives
  | logic : Fulfils (key% "logic_declared (Environment) -> ø") [.atom "Environment"] .any
/-- Such a function that ends leaves the environment standing, in a world that came of the first by licensed steps, and gives a value of its type. -/
theorem Fulfils.answers {takes : List Ty} {gives : Ty} {values : List Value} (offers : Fulfils key takes gives) (fine : Fine environment_ground s [] globals objects) (are : Typing.Each (environment_ground.is s (environment_ground.shown s [] objects)) takes values)
    (runs : Runs exported ⟨[], globals, objects, world⟩ key values after (.value value)) : Left environment_ground s [] objects after (.plain gives) value := by
  cases offers with
  | typed signed =>
    obtain ⟨-, depth, function, last, ending, known_, long, ran, called_, rfl⟩ := runs
    obtain ⟨function', known', -, answers⟩ := kept_promise environment_typed signed depth
    cases known_.symm.trans known'
    have kept := answers s [] [] values globals objects world fine (by simp [List.lookup]) are
    rw [List.nil_append, ran] at kept
    obtain ⟨last_locals, globals', objects', world'⟩ := last
    cases ending <;> simp [called] at called_ <;> subst called_ <;> exact kept
  | logic =>
    rcases are with _ | ⟨one, _ | _⟩
    obtain rfl := environment_of one
    obtain ⟨last, goes⟩ := Calls.finished (fun depth => logic_declared_goes depth (state := ⟨[], globals, objects, world⟩) fine) runs
    exact goes.left (.any _)

/-- One that takes the environment alone. -/
theorem made_on {gives : Ty} (offers : Fulfils key [.atom "Environment"] gives) (fine : Fine environment_ground s [] globals objects) (runs : Runs exported ⟨[], globals, objects, world⟩ key [.object s.r.record] after (.value value)) :
    ∃ next : Setting, s.Grows next ∧ s.world.Became s.all s.waits next.world next.all next.waits ∧ Upright next.world next.r next.waits next.all after ∧ Fine environment_ground next [] after.globals after.objects := by
  have bare : after.locals = [] := by obtain ⟨-, _, _, _, _, -, -, -, -, rfl⟩ := runs; rfl
  obtain ⟨next, grows, -, fine', -⟩ := offers.answers fine (.cons (.atom .environment) .nil) runs
  obtain ⟨_, _, _, world'⟩ := after
  cases bare
  exact ⟨next, grows, grows.became, by have := good_upright (world := world') fine'.good; exact this, fine'⟩

/-- Equality and the laws of it. -/
theorem equality_declared_made (fine : Fine environment_ground s [] globals objects) (runs : Runs exported ⟨[], globals, objects, world⟩ (key% "equality_declared (Environment) -> int") [.object s.r.record] after (.value value)) :
    ∃ next : Setting, s.Grows next ∧ s.world.Became s.all s.waits next.world next.all next.waits ∧ Upright next.world next.r next.waits next.all after ∧ Fine environment_ground next [] after.globals after.objects := made_on (gives := .int) (.typed (by constructor)) fine runs
/-- What is true and false, and the laws of them. -/
theorem logic_declared_made (fine : Fine environment_ground s [] globals objects) (runs : Runs exported ⟨[], globals, objects, world⟩ (key% "logic_declared (Environment) -> ø") [.object s.r.record] after (.value value)) :
    ∃ next : Setting, s.Grows next ∧ s.world.Became s.all s.waits next.world next.all next.waits ∧ Upright next.world next.r next.waits next.all after ∧ Fine environment_ground next [] after.globals after.objects := made_on .logic fine runs
/-- None of the constants these functions keep is made yet. -/
def NoneKept (globals : List (String × Value)) : Prop := ∀ key of, (key, of) ∈ kept_types → globals.lookup key = none
/-- An environment that stands before any constant of these was asked is one they may be run from. -/
theorem fine_first (h : Upright s.world s.r s.waits s.all ⟨[], globals, objects, world⟩) (words : ∀ id, s.waits id → s.world.Word id) (unkept : NoneKept globals) : Fine environment_ground s [] globals objects :=
  ⟨⟨⟨h.settled, h.counted, h.enrolled, h.equipped, h.kept⟩, words⟩, fun key of among value is => by rw [unkept key of among] at is; cases is⟩
rests_on equality_declared_made
rests_on logic_declared_made
rests_on fine_first
end Language.Kernel
