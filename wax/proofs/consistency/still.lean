/- What computes to nothing but itself: a level's type, and a type as it is declared. -/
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
/-- A type declared to lie in a level, given no arguments, lies in that alone; given some, it has no type. -/
theorem Typed.level_is (zeroed : world.Zeroed) {id : Int} {names : List String} {level : Level} {kind : Kind} (known : world.declared id = some ⟨names, .sort level, kind⟩) {levels : List Level} {arguments : List Term} {sort : Term} (typed : Typed world h ((Term.constant id levels).applied arguments) sort) :
    arguments = [] ∧ sort = .sort (level.given names levels) := by
  have alone {sort : Term} (typed : Typed world h (.constant id levels) sort) : sort = .sort (level.given names levels) := by
    cases typed with
    | constant known' => cases known.symm.trans known'; rfl
    | number is => cases is
  have never {f one type : Term} (typed : Typed world h (.apply f one) type) : ∃ type' domain body, Typed world h f type' ∧ Becomes world h type' (.pi domain body) := by
    generalize whole : Term.apply f one = t at typed
    cases typed with
    | apply f_ is => cases whole; exact ⟨_, _, _, f_, is⟩
    | number is => subst whole; cases is
    | _ => cases whole
  cases arguments with
  | nil => exact ⟨rfl, alone typed⟩
  | cons one rest =>
    exfalso
    have head : ∀ {rest : List Term} {f type : Term}, Typed world h (f.applied rest) type → ∃ type', Typed world h f type' := fun {rest} => by
      induction rest with
      | nil => exact fun typed => ⟨_, typed⟩
      | cons one rest ih => intro f _ typed; obtain ⟨_, typed⟩ := ih (f := .apply f one) typed; obtain ⟨_, _, _, typed, _⟩ := never typed; exact ⟨_, typed⟩
    obtain ⟨_, inner⟩ := head (f := .apply _ one) typed
    obtain ⟨_, _, _, f_, is⟩ := never inner
    cases is.sort_still zeroed (alone f_)
end Language.Kernel
