/- What the kernel declares by itself, started from a program's own environment: equality, true and false, the counts and the ints. Each statement that ends leaves an environment
   from which the next may start, in a world that came of the one before by licensed steps. -/
import program_start
import logic_made
import numbers_made
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {s : Setting} {places : List Nat} {state after : State} {e value : Value} {key : String}

/-- The program's environment stands, each promise that waits is a word for a type, and each constant that the kernel's own laws keep holds a value of its type where one was made. -/
def LawsReady (s : Setting) (places : List Nat) (state : State) : Prop := ∃ theirs warm, Forms.Alike checker_constants theirs places state warm ∧ Upright s.world s.r s.waits s.all warm ∧ Fine environment_ground s [] warm.globals warm.objects
theorem LawsReady.started (h : LawsReady s places state) : Started s.world s.r s.waits s.all places state := let ⟨theirs, warm, alike, upright, _⟩ := h; ⟨theirs, warm, alike, upright⟩

/-- A program that has made none of the constants these functions keep has such an environment where it has one that stands. -/
theorem laws_ready_first (h : Started s.world s.r s.waits s.all places state) (words : ∀ id, s.waits id → s.world.Word id) (unkept : NoneKept state.globals) : LawsReady s places state := by
  obtain ⟨theirs, warm, alike, upright⟩ := h
  refine ⟨theirs, warm, alike, upright, ⟨⟨upright.settled, upright.counted, upright.enrolled, upright.equipped, upright.kept⟩, words⟩, fun key of among value is => ?_⟩
  have apart := kept_beside key of among
  rcases alike.missing key (unkept key of among) with none_ | ⟨constant, there, rfl, -⟩
  · rw [none_] at is; cases is
  · have within : checker_constants.all (fun constant => ground_keys.contains constant.key) = true := by decide +kernel
    exact absurd rfl (apart _ (List.contains_iff_mem.mp (List.all_eq_true.mp within constant there)))
rests_on laws_ready_first

/-- What such a call leaves, seen from the program's own state. -/
def LawsStart (s : Setting) (goes : Setting → Prop) (places : List Nat) (after : State) : Prop :=
  ∃ (next : Setting) (more : List Nat), goes next ∧ s.world.Became s.all s.waits next.world next.all next.waits ∧ LawsReady next (places ++ more) after
theorem laws_start {goes : Setting → Prop} (made : ∀ {globals : List (String × Value)} {objects : List Object} {world : Host.World} {after : State} {value : Value}, Fine environment_ground s [] globals objects →
      Runs exported ⟨[], globals, objects, world⟩ key [.object s.r.record] after (.value value) →
      ∃ next : Setting, goes next ∧ s.world.Became s.all s.waits next.world next.all next.waits ∧ Upright next.world next.r next.waits next.all after ∧ Fine environment_ground next [] after.globals after.objects)
    (h : LawsReady s places state) (env : Like places e (.object s.r.record)) (runs : Runs exported state key [e] after (.value value)) : LawsStart s goes places after := by
  obtain ⟨theirs, warm, alike, upright, fine⟩ := h
  obtain ⟨more, after', outcome', ⟨deep, depth, body, last, ending, known, long, ran, called_, left⟩, alike', ends⟩ := runs_like alike (.cons env .nil) runs (by nofun)
  cases ends with | value same =>
  obtain ⟨next, does, became, ⟨a, b, c, d, f⟩, fine'⟩ := made (after := { last with locals := [] }) fine ⟨deep, depth, body, last, ending, known, long, ran, called_, rfl⟩
  subst left
  exact ⟨next, more, does, became, theirs, _, alike', ⟨a, b, c, d, f⟩, fine'⟩

/-- Equality with its laws. -/
theorem equality_started (h : LawsReady s places state) (env : Like places e (.object s.r.record)) (runs : Runs exported state (key% "equality_declared (Environment) -> int") [e] after (.value value)) :
    LawsStart s s.Grows places after := laws_start equality_declared_made h env runs
/-- What is true and false with its laws. -/
theorem logic_started (h : LawsReady s places state) (env : Like places e (.object s.r.record)) (runs : Runs exported state (key% "logic_declared (Environment) -> ø") [e] after (.value value)) :
    LawsStart s s.Grows places after := laws_start logic_declared_made h env runs
/-- The counts, where the environment has none. -/
theorem count_started (uncounted : s.world.counting = none) (none_ : s.r.counts = []) (h : LawsReady s places state) (env : Like places e (.object s.r.record))
    (runs : Runs exported state (key% "count_declared (Environment) -> int") [e] after (.value value)) : LawsStart s s.Grows places after :=
  laws_start (fun fine runs => count_declared_made fine uncounted none_ runs) h env runs
/-- The ints, where it has none. -/
theorem int_started (unsigned : s.world.signs = none) (h : LawsReady s places state) (env : Like places e (.object s.r.record)) (runs : Runs exported state (key% "int_declared (Environment) -> int") [e] after (.value value)) :
    LawsStart s s.Follows places after := laws_start (fun fine runs => int_declared_made fine unsigned runs) h env runs
rests_on equality_started
rests_on logic_started
rests_on count_started
rests_on int_started
end Language.Kernel
