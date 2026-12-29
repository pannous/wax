/- A level's type computes to nothing but itself, and neither does a variable that stands for a type. -/
import rules_taken
namespace Language.Kernel
variable {world : World} {h : Hypotheses}
/-- The counts' zero is a constant. -/
def World.Zeroed (world : World) : Prop := ∀ counting, world.counting = some counting → ∃ id, counting.zero = .constant id []
theorem applied_no_sort {level : Level} : ∀ {arguments : List Term} {f : Term}, (∀ level, f ≠ .sort level) → f.applied arguments ≠ .sort level := fun {arguments} => by
  induction arguments with
  | nil => exact fun never => never level
  | cons one rest ih => exact fun _ => ih (f := .apply _ one) nofun
theorem Typed.of_sort {level : Level} {one type : Term} (typed : Typed world h one type) (same : one = .sort level) : type = .sort (.successor level) := by
  cases typed with
  | sort => cases same; rfl
  | number is => subst same; cases is
  | _ => cases same
theorem Becomes.sort_still (zeroed : world.Zeroed) {level : Level} {one other : Term} : Becomes world h one other → one = .sort level → other = .sort level
  | .here _, same => same
  | .past _ is rest, same => rest.sort_still zeroed (is.sort_still zeroed same)
  | .iota .., same | .lifted .., same | .induced .., same => absurd same (applied_no_sort nofun)
  | .none _ is, same | .next _ is _, same => by subst same; cases is
  | .expanded _ _ typed is _ _ _, same => absurd (is.sort_still zeroed (typed.of_sort same)) (applied_no_sort nofun)
  | .only _ _ _ typed is _ _ _, same => absurd (is.sort_still zeroed (typed.of_sort same)) (applied_no_sort nofun)
  | .first known _, same => by obtain ⟨_, is⟩ := zeroed _ known; rw [is] at same; cases same
theorem applied_no_variable {key : Int} : ∀ {arguments : List Term} {f : Term}, (∀ key, f ≠ .free key) → f.applied arguments ≠ .free key := fun {arguments} => by
  induction arguments with
  | nil => exact fun never => never key
  | cons one rest ih => exact fun _ => ih (f := .apply _ one) nofun
theorem Typed.of_variable {key : Int} {level : Level} (lies : h key = some (.sort level)) {one type : Term} (typed : Typed world h one type) (same : one = .free key) : type = .sort level := by
  cases typed with
  | free known => cases same; exact Option.some.inj (known.symm.trans lies)
  | number is => subst same; cases is
  | _ => cases same
theorem Becomes.variable_still (zeroed : world.Zeroed) {key : Int} {level : Level} (lies : h key = some (.sort level)) {one other : Term} : Becomes world h one other → one = .free key → other = .free key
  | .here _, same => same
  | .past _ is rest, same => rest.variable_still zeroed lies (is.variable_still zeroed lies same)
  | .iota .., same | .lifted .., same | .induced .., same => absurd same (applied_no_variable nofun)
  | .none _ is, same | .next _ is _, same => by subst same; cases is
  | .expanded _ _ typed is _ _ _, same => absurd (is.sort_still zeroed (typed.of_variable lies same)) (applied_no_sort nofun)
  | .only _ _ _ typed is _ _ _, same => absurd (is.sort_still zeroed (typed.of_variable lies same)) (applied_no_sort nofun)
  | .first known _, same => by obtain ⟨_, is⟩ := zeroed _ known; rw [is] at same; cases same
end Language.Kernel
