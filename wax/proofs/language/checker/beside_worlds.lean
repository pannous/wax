/- A world with one constant more, of which the environment does not tell: all that it tells is as true there. What fits in every such world names no such constant, for it takes one level in one and two in another. -/
import declaring
import held_once
import told_larger
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World}

/-- An assumption of a type, of these levels: what is declared of a constant only to see that nothing names it. -/
def Declared.supposed (levels : List String) : Declared := ⟨levels, .sort .zero, .postulate⟩
/-- What an environment tells of a world it tells of the world with a constant it says nothing of. -/
theorem Tells.with {roll : List (Nat × Object)} {seen : List Object} {environment : Value} {id : Int} {declared : Declared} (h : Tells world roll seen environment) (unknown : world.declared id = none) : Tells (world.with id declared) roll seen environment := by
  obtain ⟨address, fields, log, items, rfl, there, log_is, listed, each, speaks, taken⟩ := h
  have within : world.Within (world.with id declared) := ⟨fun {other _ _ _} is => ⟨_, by rw [World.with_apart fun same => by rw [same, unknown] at is; cases is]; exact is, .inr rfl⟩, fun is => is, fun is => is, fun is => is, fun is => is, fun is => is, fun is => is, fun is => is⟩
  refine ⟨address, fields, log, items, rfl, there, log_is, listed, fun other value high is => ?_, speaks.with within, taken⟩
  obtain ⟨now, known, says, founds⟩ := each other value high is
  exact ⟨now, by rw [World.with_apart fun same => by rw [same, unknown] at known; cases known]; exact known, says, founds⟩
theorem Ready.with {own : Nat → Bool} {environment : Value} {shared : List (String × Value)} {objects : List Object} {id : Int} {declared : Declared} (h : Ready world own environment shared objects) (unknown : world.declared id = none) : Ready (world.with id declared) own environment shared objects :=
  ⟨h.stand, h.tells.with unknown, h.rows, h.constants⟩
rests_on Ready.with
theorem World.Settled.supposing (settled : world.Settled) {id : Int} {levels : List String} (named : id ≠ 0) (unknown : world.declared id = none) (bare : world.block id = none) : (world.with id (.supposed levels)).Settled :=
  settled.with named ⟨fun _ is => by (rw [unknown] at is; cases is), bare⟩ trivial (fun _ is => by simp [Declared.supposed, Term.named] at is) .postulate
rests_on World.Settled.supposing
/-- What a term that fits names of what is declared has as many levels as that. -/
theorem Fit.part {types : List Term} {term : Term} : ∀ {depth}, Fit world types depth term → ∀ part ∈ term.named, ∀ declared, world.declared part.1 = some declared → part.2 = declared.levels.length := by
  induction term with
  | constant => intro _ h part is; simp only [Term.named, List.mem_singleton] at is; subst is; exact h
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro _ h part is; simp only [Term.named, List.mem_append] at is; exact is.elim (ih h.1 part) (jh h.2 part)
  | letIn _ _ _ ih jh kh => intro _ h part is; simp only [Term.named, List.mem_append] at is; exact is.elim (·.elim (ih h.1 part) (jh h.2.1 part)) (kh h.2.2 part)
  | projection _ _ _ ih => exact fun h => ih h.2
  | _ => intro _ _ part is; simp [Term.named] at is
/-- It fits any world that has what it names at those levels. -/
theorem Fit.wherever {larger : World} {types : List Term} {term : Term} (so : ∀ part ∈ term.named, ∀ declared, larger.declared part.1 = some declared → part.2 = declared.levels.length) : ∀ {depth}, Fit world types depth term → Fit larger types depth term := by
  induction term with
  | constant id levels => exact fun _ => so (id, levels.length) (by simp [Term.named])
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih (fun part is => so part (by simp [Term.named, is])) a, jh (fun part is => so part (by simp [Term.named, is])) b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih (fun part is => so part (by simp [Term.named, is])) a, jh (fun part is => so part (by simp [Term.named, is])) b, kh (fun part is => so part (by simp [Term.named, is])) c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih (fun part is => so part is) a⟩
  | _ => exact fun h => h
rests_on Fit.part
rests_on Fit.wherever
end Language.Kernel
