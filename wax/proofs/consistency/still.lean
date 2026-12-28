/- What computes to nothing but itself: a level's type, and a type as it is declared. -/
import sound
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
/-- What is given to something is given to a function. -/
theorem Typed.function_of {f one type : Term} (typed : Typed world h (.apply f one) type) : ∃ type' domain body, Typed world h f type' ∧ Becomes world h type' (.pi domain body) := by
  generalize whole : Term.apply f one = t at typed
  cases typed with
  | apply f_ is => cases whole; exact ⟨_, _, _, f_, is⟩
  | number is => subst whole; cases is
  | _ => cases whole
/-- A type declared to lie in a level, given no arguments, lies in that alone; given some, it has no type. -/
theorem Typed.level_is (zeroed : world.Zeroed) {id : Int} {names : List String} {level : Level} {kind : Kind} (known : world.declared id = some ⟨names, .sort level, kind⟩) {levels : List Level} {arguments : List Term} {sort : Term} (typed : Typed world h ((Term.constant id levels).applied arguments) sort) :
    arguments = [] ∧ sort = .sort (level.given names levels) := by
  have alone {sort : Term} (typed : Typed world h (.constant id levels) sort) : sort = .sort (level.given names levels) := by
    cases typed with
    | constant known' => cases known.symm.trans known'; rfl
    | number is => cases is
  cases arguments with
  | nil => exact ⟨rfl, alone typed⟩
  | cons one rest =>
    exfalso
    obtain ⟨_, inner⟩ := Typed.applied_head (f := .apply _ one) typed
    obtain ⟨_, _, _, f_, is⟩ := inner.function_of
    cases is.sort_still zeroed (alone f_)
theorem applied_no_constant {id : Int} {levels : List Level} {arguments : List Term} {last : Term} {f : Term} : f.applied (arguments ++ [last]) ≠ .constant id levels := by simp [Term.applied]
/-- A type that is only declared computes to nothing but itself. -/
theorem Becomes.type_still (zeroed : world.Zeroed) {type : Int} (apart : ∀ counting, world.counting = some counting → ∀ levels, counting.zero ≠ .constant type levels) {names : List String} {level : Level} (known : world.declared type = some ⟨names, .sort level, .postulate⟩) {levels : List Level} {one other : Term} :
    Becomes world h one other → one = .constant type levels → other = .constant type levels
  | .here _, same => same
  | .past _ is rest, same => rest.type_still zeroed apart known (is.type_still zeroed apart known same)
  | .delta known' _, same => by cases same; cases known.symm.trans known'
  | .iota .., same | .lifted .., same | .induced .., same => absurd same applied_no_constant
  | .none _ is, same | .next _ is _, same => by subst same; cases is
  | .expanded _ _ typed is _ _ _, same => absurd (is.sort_still zeroed (Typed.level_is (arguments := []) zeroed known (same ▸ typed)).2) (applied_no_sort nofun)
  | .only _ _ _ typed is _ _ _, same => absurd (is.sort_still zeroed (Typed.level_is (arguments := []) zeroed known (same ▸ typed)).2) (applied_no_sort nofun)
  | .first known _, same => absurd same (apart _ known _)
/-- A case that holds nothing is given nothing. -/
theorem Typed.case_alone (zeroed : world.Zeroed) {type case : Int} (apart : ∀ counting, world.counting = some counting → ∀ levels, counting.zero ≠ .constant type levels) {names names' : List String} {level : Level} {own : List Level} {kind : Kind} (known : world.declared type = some ⟨names, .sort level, .postulate⟩) (known' : world.declared case = some ⟨names', .constant type own, kind⟩)
    {levels : List Level} {arguments : List Term} {type' : Term} (typed : Typed world h ((Term.constant case levels).applied arguments) type') : arguments = [] := by
  cases arguments with
  | nil => rfl
  | cons one rest =>
    obtain ⟨_, inner⟩ := Typed.applied_head (f := .apply _ one) typed
    obtain ⟨_, _, _, f_, is⟩ := inner.function_of
    cases f_ with
    | constant known'' => cases known'.symm.trans known''; exact absurd (is.type_still zeroed apart known rfl) nofun
    | number count _ => cases count
end Language.Kernel
