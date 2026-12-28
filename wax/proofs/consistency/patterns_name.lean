/- What the terms of a type with parameters name: its own constants and its own level parameters, and no others. -/
import patterns_stand
namespace Language.Kernel

variable {world : World} {among : Int → Prop} {names : List String}
/-- It rests on these constants alone, and names these level parameters alone. -/
structure Term.Keeps (world : World) (among : Int → Prop) (names : List String) (t : Term) : Prop where
  rests : ∀ id, t.rests world id → among id
  own : ∀ name ∈ t.parameters, name ∈ names
namespace Term.Keeps
theorem bound {index : Nat} : (Term.bound index).Keeps world among names := ⟨fun _ => False.elim, nofun⟩
theorem sort {level : Level} (own : ∀ name ∈ level.parameters, name ∈ names) : (Term.sort level).Keeps world among names := ⟨fun _ => False.elim, own⟩
theorem word {id : Int} {own : List String} (is : among id) (within : ∀ name ∈ own, name ∈ names) : (Term.constant id (own.map .parameter)).Keeps world among names :=
  ⟨fun _ same => same ▸ is, fun name is => within name (by simpa [Term.parameters, Level.parameters] using is)⟩
theorem apply {a b : Term} (one : a.Keeps world among names) (other : b.Keeps world among names) : (Term.apply a b).Keeps world among names := ⟨fun _ is => is.elim (one.rests _) (other.rests _), fun _ is => (List.mem_append.mp is).elim (one.own _) (other.own _)⟩
theorem binder {function : Bool} {a b : Term} (one : a.Keeps world among names) (other : b.Keeps world among names) : ((if function then Term.lambda else Term.pi) a b).Keeps world among names := by
  cases function <;> exact ⟨fun _ is => is.elim (one.rests _) (other.rests _), fun _ is => (List.mem_append.mp is).elim (one.own _) (other.own _)⟩
theorem applied {arguments : List Term} : ∀ {f : Term}, f.Keeps world among names → (∀ one ∈ arguments, one.Keeps world among names) → (f.applied arguments).Keeps world among names := by
  induction arguments with
  | nil => exact fun head _ => head
  | cons one rest ih => exact fun head each => ih (head.apply (each _ List.mem_cons_self)) fun other is => each _ (List.mem_cons_of_mem _ is)
theorem binders {count depth : Nat} : ∀ one ∈ Kernel.binders count depth, one.Keeps world among names := fun one is => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp is; exact bound
theorem gathered {function : Bool} {types : Nat → Term} {body : Term} {count : Nat} (each : ∀ place, place < count → (types place).Keeps world among names) (last : body.Keeps world among names) : (Term.gathered function count types body).Keeps world among names := by
  have general : ∀ places : List Nat, (∀ place ∈ places, place < count) → (places.foldr (fun place body => (if function then Term.lambda else Term.pi) (types place) body) body).Keeps world among names := fun places => by
    induction places with
    | nil => exact fun _ => last
    | cons place rest ih => exact fun low => (each place (low _ List.mem_cons_self)).binder (ih fun other is => low _ (List.mem_cons_of_mem _ is))
  exact general _ fun _ is => List.mem_range.mp is
theorem clear {t : Term} (clear : t.Clear) (own : t.Owns names) : t.Keeps world among names := ⟨fun _ is => absurd is clear.rests, own⟩
theorem raised {t : Term} {by_ : Nat} (keeps : t.Keeps world among names) {depth : Nat} : (t.raised by_ depth).Keeps world among names := by
  have same : ∀ {t : Term} {depth : Nat}, (∀ id, (t.raised by_ depth).rests world id ↔ t.rests world id) ∧ (t.raised by_ depth).parameters = t.parameters := fun {t} => by
    induction t <;> intros <;> simp_all [Term.raised, Term.rests, Term.parameters]
  exact ⟨fun id is => keeps.rests id ((same.1 id).mp is), fun name is => keeps.own name (same.2 ▸ is)⟩
theorem more {others : List String} {t : Term} (keeps : t.Keeps world among names) (within : ∀ name ∈ names, name ∈ others) : t.Keeps world among others := ⟨keeps.rests, fun name is => within name (keeps.own name is)⟩
end Term.Keeps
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
theorem param_keeps {place : Nat} (low : place < pattern.params) : (pattern.param place).Keeps world (· ∈ pattern.ids) pattern.names := let ⟨clear, _, _, own⟩ := said.params place low; .clear clear own
theorem field_keeps {shape : Shape} (among : shape ∈ pattern.cases) {place : Nat} (low : place < shape.fields) : (shape.field place).Keeps world (· ∈ pattern.ids) pattern.names := let ⟨clear, _, _, own⟩ := said.fields shape among place low; .clear clear own
omit said in
theorem at_type_keeps {depth : Nat} : (pattern.at_type depth).Keeps world (· ∈ pattern.ids) pattern.names := (Term.Keeps.word type_among fun _ is => is).applied .binders
omit said in
theorem at_case_keeps {shape : Shape} (among : shape ∈ pattern.cases) {params fields : Nat} {held : List Term} (each : ∀ one ∈ held, one.Keeps world (· ∈ pattern.ids) pattern.names) : (pattern.at_case shape params fields held).Keeps world (· ∈ pattern.ids) pattern.names := by
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  exact (Term.Keeps.word (case_among ⟨place, low⟩) fun _ is => is).applied fun one is => by
    rcases List.mem_append.mp is with is | is
    · exact (List.mem_append.mp is).elim (Term.Keeps.binders one) (Term.Keeps.binders one)
    · exact each _ is
theorem header_keeps : pattern.header.Keeps world (· ∈ pattern.ids) pattern.names := .gathered (fun _ => param_keeps said) (.sort said.level)
theorem case_type_keeps {shape : Shape} (among : shape ∈ pattern.cases) : (pattern.case_type shape).Keeps world (· ∈ pattern.ids) pattern.names :=
  .gathered (fun _ => param_keeps said) (.gathered (fun _ => field_keeps said among) (by split; exacts [Term.Keeps.binder (function := false) at_type_keeps at_type_keeps, at_type_keeps]))
theorem minor_keeps {place : Nat} : (pattern.minor place).Keeps world (· ∈ pattern.ids) pattern.names := by
  unfold minor
  split
  · next shape found =>
    have among := List.mem_of_getElem? found
    refine .gathered (fun _ low => (field_keeps said among low).raised) ?_
    split
    · exact .binder (function := false) at_type_keeps (.binder (function := false) (.apply .bound .bound) (.apply .bound (at_case_keeps among (by simpa using Term.Keeps.bound))))
    · exact .apply .bound (at_case_keeps among nofun)
  · exact .sort nofun
theorem over_keeps {function : Bool} {body : Term} (last : body.Keeps world (· ∈ pattern.ids) pattern.levels) : (pattern.over function body).Keeps world (· ∈ pattern.ids) pattern.levels :=
  .gathered (fun _ low => (param_keeps said low).more names_levels_all) (.binder (.binder (function := false) (at_type_keeps.more names_levels_all) (.sort into_own)) (.gathered (fun _ _ => (minor_keeps said).more names_levels_all) last))
theorem recursor_type_keeps : pattern.recursor_type.Keeps world (· ∈ pattern.ids) pattern.levels := over_keeps said (.binder (function := false) (at_type_keeps.more names_levels_all) (.apply .bound .bound))
theorem rule_keeps {rule : Term} (among : rule ∈ pattern.facts.rules) : rule.Keeps world (· ∈ pattern.ids) pattern.levels := by
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  simp only [facts, List.getElem_mapIdx, Pattern.rule]
  have low : place < pattern.cases.length := by simpa [facts] using low
  refine over_keeps said (.gathered (fun _ low' => ((field_keeps said (List.getElem_mem low) low').raised).more names_levels_all) ?_)
  split
  · exact .binder (function := true) (at_type_keeps.more names_levels_all) (.apply (.apply (Term.Keeps.bound.applied .binders) .bound) (.apply ((Term.Keeps.word recursor_among fun _ is => is).applied .binders) .bound))
  · exact Term.Keeps.bound.applied .binders
omit said in
/-- The type of each constant it declares names its own alone. -/
theorem declared_keeps (right : pattern.Right) (stands : pattern.Declared world) {id : Int} (among : id ∈ pattern.ids) {declared : Kernel.Declared} (known : world.declared id = some declared) : declared.type.Keeps world (· ∈ pattern.ids) declared.levels := by
  obtain ⟨one, there, rfl⟩ := List.mem_map.mp among
  cases (stands.each _ there).symm.trans known
  simp only [added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
  rcases there with (rfl | ⟨_, inside, rfl⟩) | rfl
  · exact header_keeps right.said
  · exact case_type_keeps right.said inside
  · exact recursor_type_keeps right.said

/-! ### What its constants are read as -/

open Metalean
variable {ζ : Sigs} {ℓ : Nat}
open Classical in
/-- A constant of such a type, read as MetaLean's. -/
noncomputable def reading (pattern : Pattern) (η : Head ζ (.inductive pattern.template.sig)) (id : Int) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) : Expr ζ ℓ 0 :=
  if id = pattern.type then if levels.length = pattern.names.length then Template.type_word (pattern.text ζ) η (by_place _ levels) else untyped
  else if id = pattern.recursor then if levels.length = pattern.levels.length then Template.recursor (pattern.text ζ) η (by_place _ (pattern.inner_levels levels)) (pattern.inner_into levels) else untyped
  else if case : ∃ place : Fin pattern.cases.length, pattern.cases[place].id = id then if levels.length = pattern.names.length then Template.case_word (pattern.text ζ) η (by_place _ levels) case.choose else untyped
  else untyped
omit said in
theorem Right.once (right : pattern.Right) {one other : Fin pattern.cases.length} (same : pattern.cases[one].id = pattern.cases[other].id) : one = other ∧ pattern.cases[one].id ≠ pattern.recursor := by
  have := right.apart
  simp only [ids, added, List.map_cons, List.map_append, List.map_map, List.cons_append, List.nodup_cons, List.nodup_append, List.map_nil] at this
  refine ⟨Fin.ext ((List.Nodup.getElem_inj this.2.1 (hi := by simp) (hj := by simp)).mp (by simpa using same)), this.2.2.2 _ (List.mem_map.mpr ⟨_, List.getElem_mem one.isLt, rfl⟩) _ (by simp)⟩
omit said in
theorem reading_is (right : pattern.Right) {η : Head ζ (.inductive pattern.template.sig)} {M : Meanings ζ} (constants : ∀ id ∈ pattern.ids, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = pattern.reading η id levels) : pattern.Read M η where
  type := fun levels => (constants _ type_among levels).trans (ite_eq_left rfl)
  case_ := fun case _ levels => by
    have some_ : ∃ other : Fin pattern.cases.length, pattern.cases[other].id = pattern.cases[case].id := ⟨case, rfl⟩
    rw [constants _ (case_among case), reading, ite_eq_right (right.type_apart.2 case), ite_eq_right (right.once rfl).2, dite_eq_left some_, (right.once some_.choose_spec).1]
  recursor := fun levels => by rw [constants _ recursor_among, reading, ite_eq_right right.type_apart.1, ite_eq_left rfl]
end Pattern
end Language.Kernel
