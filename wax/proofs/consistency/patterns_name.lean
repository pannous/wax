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
theorem index_owns {kin : Kin} (one : kin ∈ pattern.kinds) {place : Nat} (low : place < kin.indices) : (kin.index place).Owns pattern.names := (said.indices kin one place low).2.2
theorem field_owns {kin : Kin} (one : kin ∈ pattern.kinds) {shape : Shape} (among : shape ∈ kin.cases) {place : Nat} (low : place < shape.fields) : (shape.field place).Owns pattern.names := (said.fields kin one shape among place low).2.2
omit said in
theorem at_type_owns {place depth : Nat} {indices : List Term} (each : ∀ one ∈ indices, one.Owns pattern.names) : (pattern.at_type place depth indices).Owns pattern.names :=
  (Term.Owns.word fun _ is => is).applied fun one is => (List.mem_append.mp is).elim (Term.Owns.binders one) (each one)
omit said in
theorem at_case_owns {shape : Shape} {params held : Nat} : (pattern.at_case shape params held).Owns pattern.names :=
  (Term.Owns.word fun _ is => is).applied fun one is => (List.mem_append.mp is).elim (Term.Owns.binders one) (Term.Owns.binders one)
theorem aims_own {kin : Kin} (one : kin ∈ pattern.kinds) {shape : Shape} (among : shape ∈ kin.cases) {own depth gap : Nat} (low : own < shape.holds) : ∀ one ∈ pattern.aims shape own depth gap, one.Owns pattern.names := fun _ is => by
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp is
  exact (said.aims kin one shape among own low i (List.mem_range.mp inside)).2.2.renumbered
theorem arms_own {kin : Kin} (one : kin ∈ pattern.kinds) {shape : Shape} (among : shape ∈ kin.cases) {own depth gap : Nat} (low : own < shape.holds) (place : Nat) (few : place < shape.arms own) : (shape.arms_seen own depth gap place).Owns pattern.names := (said.arms kin one shape among own low place few).2.2.renumbered
theorem targets_own {kin : Kin} (one : kin ∈ pattern.kinds) {shape : Shape} (among : shape ∈ kin.cases) {depth gap : Nat} : ∀ one ∈ targets kin.indices shape depth gap, one.Owns pattern.names := fun _ is => by
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp is
  exact (said.targets kin one shape among i (List.mem_range.mp inside)).2.2.renumbered
theorem lies_owns {kin : Kin} (one : kin ∈ pattern.kinds) {shape : Shape} (among : shape ∈ kin.cases) {gap place : Nat} (low : place < shape.size) : (pattern.lies shape gap place).Owns pattern.names := by
  obtain ⟨seat, is⟩ := Shape.seat_once.2 (⟨place, low⟩ : Fin shape.size)
  have is := congrArg Fin.val is
  cases seat with
  | inl field => rw [← show (shape.places false)[field] = place from is, lies_field]; exact (field_owns said one among field.isLt).renumbered
  | inr own => rw [← show (shape.places true)[own] = place from is, lies_own]; exact .gathered (arms_own said one among own.isLt) (at_type_owns (aims_own said one among own.isLt))
theorem header_owns {kin : Kin} (one : kin ∈ pattern.kinds) : (pattern.header kin).Owns pattern.names := .gathered (fun _ => param_owns said) (.gathered (fun _ => index_owns said one) said.level)
theorem case_type_owns (case : pattern.Case) : (pattern.case_type case.1 (pattern.shape case)).Owns pattern.names :=
  .gathered (fun _ => param_owns said) (.gathered (fun _ => lies_owns said (kin_among _) (shape_among case)) (at_type_owns (targets_own said (kin_among _) (shape_among case))))
omit said in
/-- All their cases are the cases of each. -/
theorem shapes_are {place kind : Nat} {shape : Shape} (found : pattern.shapes[place]? = some (kind, shape)) : ∃ case : pattern.Case, kind = case.1 ∧ shape = pattern.shape case := by
  obtain ⟨case, is⟩ := pattern.flat.surjective ⟨place, (List.getElem?_eq_some_iff.mp found).1⟩
  have is : pattern.spot case = place := congrArg Fin.val is
  have := shapes_at case
  rw [is, found] at this
  exact ⟨case, congrArg Prod.fst (Option.some.inj this), congrArg Prod.snd (Option.some.inj this)⟩
theorem minor_owns {place : Nat} : (pattern.minor place).Owns pattern.names := by
  unfold minor
  split
  · next found =>
    obtain ⟨case, rfl, rfl⟩ := shapes_are found
    have one := kin_among case.1; have among := shape_among case
    exact .gathered (fun _ => lies_owns said one among) (.gathered (fun _ low => .gathered (arms_own said one among low) (.apply (Term.Owns.bound.applied (aims_own said one among low)) (Term.Owns.bound.applied .binders))) (.apply (Term.Owns.bound.applied (targets_own said one among)) at_case_owns))
  · exact nofun
theorem motive_owns (s : Fin pattern.kinds.length) : (pattern.motive s).Owns pattern.levels :=
  .gathered (fun _ low => (index_owns said (kin_among s) low).renumbered.more names_levels_all) (.binder (function := false) ((at_type_owns .binders).more names_levels_all) into_own)
theorem over_owns {function : Bool} {body : Term} (last : body.Owns pattern.levels) : (pattern.over function body).Owns pattern.levels :=
  .gathered (fun _ low => (param_owns said low).more names_levels_all) (.gathered (fun s low => motive_owns said ⟨s, low⟩) (.gathered (fun _ _ => (minor_owns said).more names_levels_all) last))
theorem recursor_type_owns (s : Fin pattern.kinds.length) : (pattern.recursor_type s).Owns pattern.levels :=
  over_owns said (.gathered (fun _ low => ((index_owns said (kin_among s) low).renumbered).more names_levels_all) (.binder (function := false) ((at_type_owns .binders).more names_levels_all) (.apply (Term.Owns.bound.applied .binders) .bound)))
theorem rule_owns (s : Fin pattern.kinds.length) {rule : Term} (among : rule ∈ (pattern.facts s (pattern.kin s)).rules) : rule.Owns pattern.levels := by
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  simp only [facts, List.getElem_mapIdx, Pattern.rule]
  have low : place < (pattern.kin s).cases.length := by simpa [facts] using low
  have among := List.getElem_mem low
  refine over_owns said (.gathered (fun _ low' => (lies_owns said (kin_among s) among low').more names_levels_all) (Term.Owns.bound.applied fun one is => ?_))
  rcases List.mem_append.mp is with is | is
  · exact Term.Owns.binders one is
  · obtain ⟨own, inside, rfl⟩ := List.mem_map.mp is
    have low := List.mem_range.mp inside
    exact .gathered (fun place few => (arms_own said (kin_among s) among low place few).more names_levels_all) (.apply ((Term.Owns.word fun _ is => is).applied fun one is => (List.mem_append.mp is).elim (Term.Owns.binders one) fun is => (aims_own said (kin_among s) among low one is).more names_levels_all) (Term.Owns.bound.applied .binders))
omit said in
/-- The type of each constant they declare names its own level parameters alone. -/
theorem declared_owns (right : pattern.Right) (stands : pattern.Declared world) {id : Int} (among : id ∈ pattern.ids) {declared : Kernel.Declared} (known : world.declared id = some declared) : declared.type.Owns declared.levels := by
  obtain ⟨one, there, rfl⟩ := List.mem_map.mp among
  cases (stands.each _ there).symm.trans known
  obtain ⟨s, there⟩ := added_own there
  rcases own_is there with rfl | ⟨at_, rfl⟩ | rfl
  · exact header_owns right.said (kin_among s)
  · exact case_type_owns right.said ⟨s, at_⟩
  · exact recursor_type_owns right.said s

/-! ### What its constants are read as -/

open Metalean
variable {ζ : Sigs} {ℓ : Nat}
open Classical in
/-- A constant of such types, read as MetaLean's, where what they say is read by these words. -/
noncomputable def reading (pattern : Pattern) (M : Meanings ζ) (η : Head ζ (.inductive pattern.template.sig)) (id : Int) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) : Expr ζ ℓ 0 :=
  if type : ∃ s : Fin pattern.kinds.length, (pattern.kin s).type = id then if levels.length = pattern.names.length then Branching.type_word (pattern.text M) η (by_place _ levels) type.choose else untyped
  else if recursor : ∃ s : Fin pattern.kinds.length, (pattern.kin s).recursor = id then if levels.length = pattern.levels.length then Branching.recursor (pattern.text M) η (by_place _ (pattern.inner_levels levels)) (pattern.inner_into levels) recursor.choose else untyped
  else if case : ∃ case : pattern.Case, (pattern.shape case).id = id then if levels.length = pattern.names.length then Branching.case_word (pattern.text M) η (by_place _ levels) case.choose else untyped
  else untyped
omit said in
/-- What is declared of one id is declared once. -/
theorem Right.once (right : pattern.Right) {s s' : Fin pattern.kinds.length} {one other : Int × Entry} (inside : one ∈ pattern.own s (pattern.kin s)) (inside' : other ∈ pattern.own s' (pattern.kin s')) (same : one.1 = other.1) : one = other := List.inj_on_of_nodup_map right.apart (own_among inside) (own_among inside') same
omit said in
theorem Right.recursors_once (right : pattern.Right) {s s' : Fin pattern.kinds.length} (same : (pattern.kin s).recursor = (pattern.kin s').recursor) : s = s' :=
  right.types_once s s' (by have := congrArg (·.2.1.kind) (right.once own_recursor own_recursor same); injection this with facts; exact congrArg Recursor.of facts)
omit said in
theorem Right.cases_once (right : pattern.Right) {one other : pattern.Case} (same : (pattern.shape one).id = (pattern.shape other).id) : one = other := by
  have type : (pattern.kin one.1).type = (pattern.kin other.1).type := by
    have := congrArg (·.2.1.kind) (right.once (own_case one) (own_case other) same)
    injection this
  obtain ⟨s, one⟩ := one; obtain ⟨s', other⟩ := other
  obtain rfl := right.types_once s s' type
  have apart := right.apart
  rw [ids, added, List.map_flatten, List.nodup_flatten] at apart
  have here := apart.1 ((pattern.own s (pattern.kin s)).map (·.1)) (List.mem_map.mpr ⟨_, List.mem_iff_getElem.mpr ⟨s, by rw [List.length_mapIdx]; exact s.isLt, by rw [List.getElem_mapIdx, ← kin_is s.isLt]⟩, rfl⟩)
  have within_ : ((pattern.kin s).cases.map (·.id)).Nodup := by
    simp only [own, List.map_cons, List.map_append, List.map_map, List.cons_append, List.nodup_cons, List.nodup_append] at here
    exact here.2.1
  exact congrArg (Sigma.mk s) (Fin.ext ((List.Nodup.getElem_inj within_ (hi := by simp) (hj := by simp)).mp (by simpa using same)))
omit said in
theorem reading_is (right : pattern.Right) {η : Head ζ (.inductive pattern.template.sig)} {M : Meanings ζ} (constants : ∀ id ∈ pattern.ids, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = pattern.reading M η id levels) : pattern.Read M η where
  type := fun s _ levels => by
    have some_ : ∃ other : Fin pattern.kinds.length, (pattern.kin other).type = (pattern.kin s).type := ⟨s, rfl⟩
    rw [constants _ (type_among s), reading, dite_eq_left some_, right.types_once _ _ some_.choose_spec]
  case_ := fun case _ levels => by
    have some_ : ∃ other : pattern.Case, (pattern.shape other).id = (pattern.shape case).id := ⟨case, rfl⟩
    rw [constants _ (case_among case), reading, dite_eq_right fun is => ?_, dite_eq_right fun is => ?_, dite_eq_left some_, right.cases_once some_.choose_spec]
    · obtain ⟨s, is⟩ := is; exact absurd (congrArg (·.2.1.kind) (right.once own_recursor (own_case case) is)) nofun
    · obtain ⟨s, is⟩ := is; exact absurd (congrArg (·.2.1.kind) (right.once own_type (own_case case) is)) nofun
  recursor := fun s _ levels => by
    have some_ : ∃ other : Fin pattern.kinds.length, (pattern.kin other).recursor = (pattern.kin s).recursor := ⟨s, rfl⟩
    rw [constants _ (recursor_among s), reading, dite_eq_right fun is => ?_, dite_eq_left some_, right.recursors_once some_.choose_spec]
    obtain ⟨s', is⟩ := is; exact absurd (congrArg (·.2.1.kind) (right.once own_type own_recursor is)) nofun
end Pattern
end Language.Kernel
