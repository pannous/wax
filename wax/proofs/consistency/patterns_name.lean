/- What the terms of a type with cases name: no level parameter but its own. -/
import patterns_stand
namespace Language.Kernel

variable {world : World} {names : List String}
namespace Term.Owns
theorem bound {index : Nat} : (Term.bound index).Owns names := nofun
theorem word {id : Int} {own : List String} (within : ∀ name ∈ own, name ∈ names) : (Term.constant id (own.map .parameter)).Owns names := fun name is => within name (by simpa [Term.parameters, Level.parameters] using is)
theorem apply {a b : Term} (one : a.Owns names) (other : b.Owns names) : (Term.apply a b).Owns names := fun _ is => (List.mem_append.mp is).elim (one _) (other _)
theorem binder {function : Bool} {a b : Term} (one : a.Owns names) (other : b.Owns names) : ((if function then Term.lambda else Term.pi) a b).Owns names := by
  cases function <;> exact fun _ is => (List.mem_append.mp is).elim (one _) (other _)
theorem applied {arguments : List Term} : ∀ {f : Term}, f.Owns names → (∀ one ∈ arguments, one.Owns names) → (f.applied arguments).Owns names := by
  induction arguments with
  | nil => exact fun head _ => head
  | cons one rest ih => exact fun head each => ih (head.apply (each _ List.mem_cons_self)) fun other is => each _ (List.mem_cons_of_mem _ is)
theorem binders {count depth : Nat} : ∀ one ∈ Kernel.binders count depth, one.Owns names := fun one is => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp is; exact bound
theorem gathered {function : Bool} {types : Nat → Term} {body : Term} {count : Nat} (each : ∀ place, place < count → (types place).Owns names) (last : body.Owns names) : (Term.gathered function count types body).Owns names := by
  have general : ∀ places : List Nat, (∀ place ∈ places, place < count) → (places.foldr (fun place body => (if function then Term.lambda else Term.pi) (types place) body) body).Owns names := fun places => by
    induction places with
    | nil => exact fun _ => last
    | cons place rest ih => exact fun low => (each place (low _ List.mem_cons_self)).binder (ih fun other is => low _ (List.mem_cons_of_mem _ is))
  exact general _ fun _ is => List.mem_range.mp is
theorem renumbered {t : Term} {new : Nat → Nat} (owns : t.Owns names) {depth : Nat} : (t.renumbered new depth).Owns names := by
  have same : ∀ {t : Term} {depth : Nat}, (t.renumbered new depth).parameters = t.parameters := fun {t} => by
    induction t <;> intros <;> simp_all [Term.renumbered, Term.parameters]
  exact fun name is => owns name (same ▸ is)
theorem more {others : List String} {t : Term} (owns : t.Owns names) (within : ∀ name ∈ names, name ∈ others) : t.Owns others := fun name is => within name (owns name is)
end Term.Owns
namespace Pattern
variable {pattern : Pattern}
theorem names_levels_all : ∀ name ∈ pattern.names, name ∈ pattern.levels := fun _ => names_levels
theorem into_own : ∀ name ∈ pattern.into.parameters, name ∈ pattern.levels := fun name is => by
  unfold Pattern.into at is; unfold Pattern.levels
  split at is
  · next anywhere => rw [ite_eq_left anywhere]; simp only [Level.parameters, List.mem_singleton] at is; simp [is]
  · cases is
variable (said : pattern.Says)
include said
theorem param_owns {place : Nat} (low : place < pattern.params) : (pattern.param place).Owns pattern.names := (said.params place low).2.2
theorem index_owns {place : Nat} (low : place < pattern.indices) : (pattern.index place).Owns pattern.names := (said.indices place low).2.2
theorem field_owns {shape : Shape} (among : shape ∈ pattern.cases) {place : Nat} (low : place < shape.fields) : (shape.field place).Owns pattern.names := (said.fields shape among place low).2.2
omit said in
theorem at_type_owns {depth : Nat} {indices : List Term} (each : ∀ one ∈ indices, one.Owns pattern.names) : (pattern.at_type depth indices).Owns pattern.names :=
  (Term.Owns.word fun _ is => is).applied fun one is => (List.mem_append.mp is).elim (Term.Owns.binders one) (each one)
omit said in
theorem at_case_owns {shape : Shape} {params held : Nat} : (pattern.at_case shape params held).Owns pattern.names :=
  (Term.Owns.word fun _ is => is).applied fun one is => (List.mem_append.mp is).elim (Term.Owns.binders one) (Term.Owns.binders one)
theorem aims_own {shape : Shape} (among : shape ∈ pattern.cases) {own depth gap : Nat} (low : own < shape.holds) : ∀ one ∈ pattern.aims shape own depth gap, one.Owns pattern.names := fun one is => by
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp is
  exact (said.aims shape among own low i (List.mem_range.mp inside)).2.2.renumbered
theorem targets_own {shape : Shape} (among : shape ∈ pattern.cases) {depth gap : Nat} : ∀ one ∈ pattern.targets shape depth gap, one.Owns pattern.names := fun one is => by
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp is
  exact (said.targets shape among i (List.mem_range.mp inside)).2.2.renumbered
theorem lies_owns {shape : Shape} (among : shape ∈ pattern.cases) {gap place : Nat} (low : place < shape.size) : (pattern.lies shape gap place).Owns pattern.names := by
  obtain ⟨one, is⟩ := Shape.seat_once.2 (⟨place, low⟩ : Fin shape.size)
  have is := congrArg Fin.val is
  cases one with
  | inl field => rw [← show (shape.places false)[field] = place from is, lies_field]; exact (field_owns said among field.isLt).renumbered
  | inr own => rw [← show (shape.places true)[own] = place from is, lies_own]; exact at_type_owns (aims_own said among own.isLt)
theorem header_owns : pattern.header.Owns pattern.names := .gathered (fun _ => param_owns said) (.gathered (fun _ => index_owns said) said.level)
theorem case_type_owns {shape : Shape} (among : shape ∈ pattern.cases) : (pattern.case_type shape).Owns pattern.names :=
  .gathered (fun _ => param_owns said) (.gathered (fun _ => lies_owns said among) (at_type_owns (targets_own said among)))
theorem minor_owns {place : Nat} : (pattern.minor place).Owns pattern.names := by
  unfold minor
  split
  · next shape found =>
    have among := List.mem_of_getElem? found
    exact .gathered (fun _ => lies_owns said among) (.gathered (fun _ low => .apply (Term.Owns.bound.applied (aims_own said among low)) .bound) (.apply (Term.Owns.bound.applied (targets_own said among)) at_case_owns))
  · exact nofun
theorem over_owns {function : Bool} {body : Term} (last : body.Owns pattern.levels) : (pattern.over function body).Owns pattern.levels :=
  .gathered (fun _ low => (param_owns said low).more names_levels_all) (.binder (.gathered (fun _ low => (index_owns said low).more names_levels_all) (.binder (function := false) ((at_type_owns .binders).more names_levels_all) into_own)) (.gathered (fun _ _ => (minor_owns said).more names_levels_all) last))
theorem recursor_type_owns : pattern.recursor_type.Owns pattern.levels :=
  over_owns said (.gathered (fun _ low => ((index_owns said low).renumbered).more names_levels_all) (.binder (function := false) ((at_type_owns .binders).more names_levels_all) (.apply (Term.Owns.bound.applied .binders) .bound)))
theorem rule_owns {rule : Term} (among : rule ∈ pattern.facts.rules) : rule.Owns pattern.levels := by
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  simp only [facts, List.getElem_mapIdx, Pattern.rule]
  have low : place < pattern.cases.length := by simpa [facts] using low
  have among := List.getElem_mem low
  refine over_owns said (.gathered (fun _ low' => (lies_owns said among low').more names_levels_all) (Term.Owns.bound.applied fun one is => ?_))
  rcases List.mem_append.mp is with is | is
  · exact Term.Owns.binders one is
  · obtain ⟨own, inside, rfl⟩ := List.mem_map.mp is
    exact .apply ((Term.Owns.word fun _ is => is).applied fun one is => (List.mem_append.mp is).elim (Term.Owns.binders one) fun is => (aims_own said among (List.mem_range.mp inside) one is).more names_levels_all) .bound
omit said in
/-- The type of each constant it declares names its own level parameters alone. -/
theorem declared_owns (right : pattern.Right) (stands : pattern.Declared world) {id : Int} (among : id ∈ pattern.ids) {declared : Kernel.Declared} (known : world.declared id = some declared) : declared.type.Owns declared.levels := by
  obtain ⟨one, there, rfl⟩ := List.mem_map.mp among
  cases (stands.each _ there).symm.trans known
  simp only [added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
  rcases there with (rfl | ⟨_, inside, rfl⟩) | rfl
  · exact header_owns right.said
  · exact case_type_owns right.said inside
  · exact recursor_type_owns right.said

/-! ### What its constants are read as -/

open Metalean
variable {ζ : Sigs} {ℓ : Nat}
open Classical in
/-- A constant of such a type, read as MetaLean's, where what it says is read by these words. -/
noncomputable def reading (pattern : Pattern) (M : Meanings ζ) (η : Head ζ (.inductive pattern.template.sig)) (id : Int) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) : Expr ζ ℓ 0 :=
  if id = pattern.type then if levels.length = pattern.names.length then Branching.type_word (pattern.text M) η (by_place _ levels) else untyped
  else if id = pattern.recursor then if levels.length = pattern.levels.length then Branching.recursor (pattern.text M) η (by_place _ (pattern.inner_levels levels)) (pattern.inner_into levels) else untyped
  else if case : ∃ place : Fin pattern.cases.length, pattern.cases[place].id = id then if levels.length = pattern.names.length then Branching.case_word (pattern.text M) η (by_place _ levels) case.choose else untyped
  else untyped
omit said in
theorem Right.once (right : pattern.Right) {one other : Fin pattern.cases.length} (same : pattern.cases[one].id = pattern.cases[other].id) : one = other ∧ pattern.cases[one].id ≠ pattern.recursor := by
  have := right.apart
  simp only [ids, added, List.map_cons, List.map_append, List.map_map, List.cons_append, List.nodup_cons, List.nodup_append, List.map_nil] at this
  refine ⟨Fin.ext ((List.Nodup.getElem_inj this.2.1 (hi := by simp) (hj := by simp)).mp (by simpa using same)), this.2.2.2 _ (List.mem_map.mpr ⟨_, List.getElem_mem one.isLt, rfl⟩) _ (by simp)⟩
omit said in
theorem reading_is (right : pattern.Right) {η : Head ζ (.inductive pattern.template.sig)} {M : Meanings ζ} (constants : ∀ id ∈ pattern.ids, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = pattern.reading M η id levels) : pattern.Read M η where
  type := fun levels => (constants _ type_among levels).trans (ite_eq_left rfl)
  case_ := fun case _ levels => by
    have some_ : ∃ other : Fin pattern.cases.length, pattern.cases[other].id = pattern.cases[case].id := ⟨case, rfl⟩
    rw [constants _ (case_among case), reading, ite_eq_right (right.type_apart.2 case), ite_eq_right (right.once rfl).2, dite_eq_left some_, (right.once some_.choose_spec).1]
  recursor := fun levels => by rw [constants _ recursor_among, reading, ite_eq_right right.type_apart.1, ite_eq_left rfl]
end Pattern
end Language.Kernel
