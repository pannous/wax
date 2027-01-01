/- A type as it is declared, which computes to nothing but itself. -/
import sound
import levels_still
namespace Language.Kernel
variable {world : World} {h : Hypotheses}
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
end Language.Kernel
