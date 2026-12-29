/- A level's type computes to nothing but itself, and neither does a variable that stands for a type, nor a function type that ends in a level. -/
import parametric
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

/-! ### A function type that ends in a level computes to nothing but itself -/

/-- A function type that ends in this level. -/
def Term.Ends (level : Level) : Term → Prop
  | .sort other => other = level
  | .pi _ body => body.Ends level
  | _ => False
theorem Term.Ends.placed {level : Level} {t : Term} {values : List Term} : ∀ {depth : Nat}, t.Ends level → (t.placed values depth).Ends level := by
  induction t with
  | pi _ _ _ jh => exact fun is => jh (depth := _ + 1) is
  | sort => exact fun is => is
  | _ => exact fun is => is.elim
theorem Term.Ends.given {level : Level} {names : List String} {levels : List Level} {t : Term} (ends : t.Ends level) : (t.given names levels).Ends (level.given names levels) := by
  induction t with
  | pi _ _ _ jh => exact jh ends
  | sort => cases ends; rfl
  | _ => exact ends.elim
theorem gathered_next {types : Nat → Term} {body : Term} {count : Nat} : Term.gathered false (count + 1) types body = .pi (types 0) (.gathered false count (fun place => types (place + 1)) body) := by
  simp [Term.gathered, List.range_succ_eq_map, List.foldr_map]
theorem gathered_ends {level : Level} {types : Nat → Term} {body : Term} {count : Nat} (ends : body.Ends level) : (Term.gathered false count types body).Ends level := by
  induction count generalizing types with
  | zero => exact ends
  | succ count ih => rw [gathered_next]; exact ih
theorem Term.Ends.no_count {level : Level} {t : Term} (ends : t.Ends level) : t.count = none := by cases t <;> first | rfl | exact ends.elim
/-- The type of such a one is a level. -/
theorem Term.Ends.type_is {level : Level} {t type : Term} (ends : t.Ends level) (typed : Typed world h t type) : ∃ level', type = .sort level' := by
  cases typed with
  | sort => exact ⟨_, rfl⟩
  | pi => exact ⟨_, rfl⟩
  | number is => exact absurd (ends.no_count.symm.trans is) nofun
  | _ => exact ends.elim
theorem applied_no_ends {level : Level} : ∀ {arguments : List Term} {f : Term}, ¬ f.Ends level → ¬ (f.applied arguments).Ends level := fun {arguments} => by
  induction arguments with
  | nil => exact id
  | cons one rest ih => exact fun _ => ih (f := .apply _ one) id
/-- Such a type computes to nothing but itself. -/
theorem Becomes.ends_still (zeroed : world.Zeroed) {level : Level} {one other : Term} : Becomes world h one other → one.Ends level → other = one
  | .here _, _ => rfl
  | .past _ is rest, ends => by have same := is.ends_still zeroed ends; exact (rest.ends_still zeroed (same ▸ ends)).trans same
  | .iota .., ends | .lifted .., ends | .induced .., ends => absurd ends (applied_no_ends id)
  | .none _ is, ends | .next _ is _, ends => absurd (ends.no_count.symm.trans is) nofun
  | .expanded _ _ typed is _ _ _, ends | .only _ _ _ typed is _ _ _, ends => by obtain ⟨_, rfl⟩ := ends.type_is typed; exact absurd (is.sort_still zeroed rfl) (applied_no_sort nofun)
  | .first known _, ends => by obtain ⟨_, is⟩ := zeroed _ known; rw [is] at ends; exact ends.elim
/-- What a constant whose type ends in this level is given leaves a type that ends in it. -/
theorem Typed.spent (zeroed : world.Zeroed) {level : Level} : ∀ {arguments : List Term} {f type : Term}, (∀ type, Typed world h f type → type.Ends level) → Typed world h (f.applied arguments) type → type.Ends level := fun {arguments} => by
  induction arguments with
  | nil => exact fun each typed => each _ typed
  | cons one rest ih =>
    intro f type each typed
    refine ih (f := .apply f one) (fun type typed => ?_) typed
    generalize whole : Term.apply f one = t at typed
    cases typed with
    | apply f_ is =>
      cases whole
      have ends := each _ f_
      have same := is.ends_still zeroed ends
      rw [← same] at ends
      exact Term.Ends.placed (t := _) (depth := 0) ends
    | number is => subst whole; cases is
    | _ => cases whole
/-- The level a type so declared lies in, given its parameters. -/
theorem Typed.level_of (zeroed : world.Zeroed) {id : Int} {names : List String} {level : Level} {type : Term} {kind : Kind} (known : world.declared id = some ⟨names, type, kind⟩) (ends : type.Ends level) {levels : List Level} {arguments : List Term} {sort : Term} (typed : Typed world h ((Term.constant id levels).applied arguments) sort) {level' : Level} (is : Becomes world h sort (.sort level')) :
    level' = level.given names levels := by
  have ends' := Typed.spent zeroed (level := level.given names levels) (fun type typed => by
    cases typed with
    | constant known' => cases known.symm.trans known'; exact ends.given
    | number is => cases is) typed
  have same := is.ends_still zeroed ends'
  rw [← same] at ends'; exact ends'
end Language.Kernel
