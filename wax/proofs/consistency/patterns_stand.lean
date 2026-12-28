/- Each constant of a type with parameters stands in an environment that declares that type. -/
import patterns_read
import still
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {world : World}
/-! ### What it says is well said in MetaLean -/

/-- What is typed by the rules where nothing is declared, and names no constant, has its type in every environment. -/
theorem Typed.anywhere (sane : E ⊢ ok) {t type : Term} (typed : Typed World.empty .none t type) (free : ∀ id, ¬ t.rests World.empty id) (bare : t.frees = []) (given_ : String → Metalean.Level ℓ) :
    E[.nil] ⊢ t.means (nowhere (ζ := ζ)) given_ (fun _ => .prop) : type.means nowhere given_ fun _ => .prop := by
  have shut : World.empty.Shut := by constructor <;> simp [World.empty, World.single]
  exact (typed.sound shut (fun _ _ _ known => by cases known) sane .nil ⟨.of fun id is => absurd is (free id), .bare bare⟩).1
theorem gathered_free {function : Bool} {types : Nat → Term} : ∀ {count : Nat} {body : Term}, (∀ place, place < count → (types place).Clear) → (∀ id, ¬ body.rests world id) → ∀ id, ¬ (Term.gathered function count types body).rests world id := fun {count} => by
  induction count with
  | zero => exact fun _ free => free
  | succ count ih =>
    intro body clear free
    rw [Term.gathered, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ← Term.gathered]
    refine ih (fun place low => clear place (by omega)) fun id is => ?_
    cases function <;> exact is.elim (clear count (by omega)).rests (free id)
theorem gathered_bare {function : Bool} {types : Nat → Term} : ∀ {count : Nat} {body : Term}, (∀ place, place < count → (types place).frees = []) → body.frees = [] → (Term.gathered function count types body).frees = [] := fun {count} => by
  induction count with
  | zero => exact fun _ bare => bare
  | succ count ih =>
    intro body each bare
    rw [Term.gathered, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ← Term.gathered]
    refine ih (fun place low => each place (by omega)) ?_
    cases function <;> simp [Term.frees, each count (by omega), bare]
/-- A level worth no more than another is read as no higher. -/
theorem Level.meant_low {one other : Level} (low : ∀ given, one.value given ≤ other.value given) (given_ : String → Metalean.Level ℓ) : one.meant given_ ≤ other.meant given_ := fun ν => by
  rw [Level.meant_value, Level.meant_value]; exact low _
namespace Pattern
variable {pattern : Pattern}
theorem text_right (sane : E ⊢ ok) (right : pattern.Right) : (pattern.text ζ).Right E where
  params := by
    have typed := right.params.anywhere sane (gathered_free (fun place low => (right.says.params place low).1) fun _ => id) (gathered_bare (fun place low => (right.says.params place low).2.2.1) rfl) (own_level pattern.names)
    rw [Term.means, Term.means, gathered_read, gathered_read] at typed
    have := (lam_inverted sane .nil typed).1
    rwa [Tele.nil_append] at this
  field := fun case place => by
    obtain ⟨clear, _, bare, _⟩ := right.says.fields _ (List.getElem_mem case.isLt) place place.isLt
    have typed := (right.fields _ (List.getElem_mem case.isLt) place place.isLt).anywhere sane
      (gathered_free (fun place low => (right.says.params place low).1) (gathered_free (fun before low => (right.says.fields _ (List.getElem_mem case.isLt) before (Nat.lt_trans low place.isLt)).1) fun _ => clear.rests))
      (gathered_bare (fun place low => (right.says.params place low).2.2.1) (gathered_bare (fun before low => (right.says.fields _ (List.getElem_mem case.isLt) before (Nat.lt_trans low place.isLt)).2.2.1) bare)) (own_level pattern.names)
    rw [Term.means, Term.means, gathered_read, gathered_read, gathered_read, gathered_read] at typed
    obtain ⟨good, inner⟩ := lam_inverted sane .nil typed
    have := (lam_inverted sane good inner).2
    rwa [Tele.nil_append] at this
  below := fun case place => (right.below _ (List.getElem_mem case.isLt) place place.isLt).imp_left fun low => Level.meant_low low _
  above := fun is => (right.above is).meant _
/-- It may be taken apart as its recursor does. -/
theorem allowed (right : pattern.Right) (levels : List (Metalean.Level ℓ)) : (pattern.text ζ).block.RecAllowed E (pattern.inner_into levels) := by
  cases anywhere : pattern.anywhere with
  | false => exact .inr (by simp [inner_into, Pattern.into, anywhere, Level.meant])
  | true =>
    obtain ⟨apart, ways⟩ := right.anywhere anywhere
    refine .inl (Template.Text.large E apart (fun case place => Level.meant_low ((right.below _ (List.getElem_mem case.isLt) place place.isLt).resolve_right (by simp [apart])) _) ?_)
    rcases ways with never | empty | ⟨shape, one⟩
    · refine .inl fun ν => ?_
      exact Nat.one_le_iff_ne_zero.mpr fun zero => never _ ((Level.meant_value (l := pattern.level) (given_ := own_level pattern.names)).symm.trans zero)
    · exact .inr (.inl (by simp [template, empty]))
    · refine .inr (.inr (decide_eq_true ⟨by simp [template, one], fun case => ?_, apart⟩))
      have none_ : ∀ one ∈ pattern.cases, one.holds = false := by simp [one, (right.single _ one).1]
      exact none_ _ (List.getElem_mem case.isLt)
end Pattern

/-! ### What a header computes to -/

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
theorem gathered_ends {level : Level} {types : Nat → Term} {count : Nat} : (Term.gathered false count types (.sort level)).Ends level := by
  unfold Term.gathered
  induction List.range count with
  | nil => rfl
  | cons _ _ ih => exact ih
theorem Term.Ends.no_count {level : Level} {t : Term} (ends : t.Ends level) : t.count = none := by cases t <;> first | rfl | exact ends.elim
variable {h : Hypotheses}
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
