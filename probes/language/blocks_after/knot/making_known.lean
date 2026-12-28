/- What a making binds is known, and names no more than what it binds before and the variables that stand for its containers. -/
import recursors_told
import staying
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types types' : List Term} {m : Making} {block : WrittenBlock} {counts : List Nat} {found : List (List CaseFound)} {some_ : Int → Prop} {level : Level} {place at_ : Nat}

/-- What a making's binders may name to begin with. -/
structure Making.Draws (m : Making) (block : WrittenBlock) : Prop where
  types : ∀ type ∈ m.types, Inside (· ∈ m.scope) type
  standing : ∀ cases ∈ m.cases, ∀ case ∈ cases, Inside (· ∈ m.scope) case
  headers : ∀ type ∈ block.types, type.type.frees = []
  cases : ∀ type ∈ block.types, ∀ case ∈ type.cases, Inside (· ∈ m.scope) case
theorem Making.Draws.seen {m' : Making} (h : m.Draws block) (types : m'.types = m.types) (cases : m'.cases = m.cases) (containers : m'.containers = m.containers) : m'.Draws block := by
  have scope : m'.scope = m.scope := by simp only [Making.scope, containers]
  exact ⟨by rw [types, scope]; exact h.types, by rw [cases, scope]; exact h.standing, h.headers, by rw [scope]; exact h.cases⟩

theorem or_those_key {entered : List (Int × Term)} : ∀ one ∈ entered, or_those some_ entered one.1 := fun one among => .inl (List.mem_map.mpr ⟨one, among, rfl⟩)
theorem Entrance.stays {term rest : Term} {entered : List (Int × Term)} (h : Entrance world types types' term entered rest) (is : Inside some_ term) : Stays some_ entered rest := h.opens.stays is
theorem EntersIndices.stays {indices : List (Int × Term)} (h : EntersIndices world types m block counts place types' indices) (draws : m.Draws block) (params : ∀ one ∈ m.parameters, some_ one.1) : ∃ rest, Stays some_ indices rest := by
  obtain ⟨type, _, rest, is, -, enters, -⟩ := h
  exact ⟨rest, enters.stays (Making.within_inside (.bare (draws.headers type (List.mem_of_getElem? is))) params)⟩
/-- The indices and the value of the type at them. -/
theorem Making.major_stays {indices : List (Int × Term)} {major : Int} {rest other : Term} (h : Stays some_ indices rest) (draws : m.Draws block) (scope : ∀ id ∈ m.scope, some_ id) (params : ∀ one ∈ m.parameters, some_ one.1)
    (is : Inside (or_those some_ (indices ++ [(major, m.type place (variables_of indices))])) other) : Stays some_ (indices ++ [(major, m.type place (variables_of indices))]) other := by
  refine h.append ⟨Making.type_inside (fun type among => (draws.types type among).wider fun id at_ => .inr (scope id at_)) (fun one among => .inr (params one among)) (.variables or_those_key), ?_⟩
  have := or_those_none (some_ := or_this (or_those some_ indices) major)
  rw [or_those_next (one := (major, m.type place (variables_of indices))) (more := []), or_those_all] at this
  exact this ▸ is
theorem MotiveMade.inside {motive : Int × Term} (h : MotiveMade world types m block counts level place types' motive) (draws : m.Draws block) (scope : ∀ id ∈ m.scope, some_ id) (params : ∀ one ∈ m.parameters, some_ one.1) : Inside some_ motive.2 := by
  obtain ⟨_, _, indices, major, enters, -, -, -, -, -, -, -, is, -⟩ := h
  obtain ⟨rest, stays⟩ := enters.stays draws params
  rw [is]
  exact (Making.major_stays stays draws scope params fun id at_ => by simp [Term.frees] at at_).over
theorem InductionMade.inside {field : Int × Term} {one : Induction} (h : InductionMade world types m field types' one) (closed : Closed (typedBy types') some_) (motives : ∀ one ∈ m.motives, some_ one.1) (key : some_ field.1) (is : Inside some_ field.2) : Inside some_ one.hypothesis.2 := by
  obtain ⟨types1, rest, given, -, later, named, -, -, -, -, rest_is, indices_is, -, -, type_is, -, -, stays⟩ := h
  have stays := stays some_ (closed.sooner later) is
  rw [type_is]
  refine (stays.leading (Making.motive_inside (fun one among => .inr (motives one among)) (fun index among => ?_) (Inside.applied.mpr ⟨fun id at_ => ?_, .variables or_those_key⟩))).over
  · exact (Inside.applied.mp (rest_is ▸ stays.last)).2 index (List.mem_of_mem_drop (indices_is ▸ among))
  · cases List.mem_singleton.mp at_; exact .inr (named ▸ key)
theorem Hypothesized.grows {entered : List (Int × Term)} {places : List Nat} {before after : List Term} {one : Induction} (h : Hypothesized world m entered places at_ before after one) : Later (typedBy before) (typedBy after) := h.1
/-- Everything a case's record tells of, known at the end; and its premise names no more than what is bound before it. -/
theorem MinorMade.known {made : Term × Minor} (h : MinorMade world m block found place at_ types types' made) (parameters : ∀ one ∈ m.parameters, Fit world types 0 (.free one.1)) (standing_fits : ∀ cases ∈ m.cases, ∀ case ∈ cases, Fit world types 0 case) : CaseKnown world types' made := by
  obtain ⟨type, case, facts, standing, types1, types2, rest, -, -, -, standing_is, made_is, enters, -, -, later1, chain, long, -, later2, -, known, -, -⟩ := h
  have each := chain.each Hypothesized.grows
  have onto : Later (typedBy types1) (typedBy types') := fun is => later2 (each.1 is)
  have standing_in : standing ∈ (m.cases.getD place []) := List.mem_of_getElem? standing_is
  have there : m.cases.getD place [] ∈ m.cases := by
    rw [List.getD_eq_getElem?_getD] at standing_in ⊢
    cases is : m.cases[place]? with
    | none => simp [is] at standing_in
    | some cases => exact List.mem_of_getElem? is
  have fields : Knows_all types' made.2.fields := fun one among => onto (enters.news one among).2
  refine ⟨made_is ▸ Fit.applied (fun value among => ?_) (((standing_fits _ there _ standing_in).still later1).still onto), fields, known, fun i among => ?_⟩
  · rcases List.mem_append.mp among with among | among
    · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
      exact ((parameters one inside).still later1).still onto
    · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
      exact ⟨_, fields one inside⟩
  · obtain ⟨place', at_'⟩ := List.mem_iff_getElem?.mp among
    obtain ⟨t, t', first, ⟨-, _, field, -, -, field_is, types3, _, _, grown, grown2, named, -, -, news, -, -, -, -, -, -, -, fits, -⟩, last⟩ := each.2 place' i at_'
    have to_end : Later (typedBy types3) (typedBy types') := fun is => later2 (last (grown2 is))
    exact ⟨fun one inside => to_end (news one inside).2, ⟨_, named ▸ fields field (List.mem_of_getElem? field_is)⟩, fun index inside => (fits index inside).still to_end⟩
theorem MinorMade.inside {made : Term × Minor} (h : MinorMade world m block found place at_ types types' made) (draws : m.Draws block) (closed : Closed (typedBy types') some_) (scope : ∀ id ∈ m.scope, some_ id) (params : ∀ one ∈ m.parameters, some_ one.1) (motives : ∀ one ∈ m.motives, some_ one.1) :
    Inside some_ made.2.premise.2 := by
  obtain ⟨type, case, facts, standing, types1, types2, rest, type_is, case_is, -, standing_is, made_is, enters, -, -, -, chain, -, indices_is, later2, -, -, -, premise_is⟩ := h
  have each := chain.each Hypothesized.grows
  have stays : Stays some_ made.2.fields rest := enters.stays (Making.within_inside ((draws.cases type (List.mem_of_getElem? type_is) case (List.mem_of_getElem? case_is)).wider scope) params)
  have closed1 := stays.closed closed fun one among => later2 (each.1 (enters.news one among).2)
  have standing_in : standing ∈ (m.cases.getD place []) := List.mem_of_getElem? standing_is
  have there : m.cases.getD place [] ∈ m.cases := by
    rw [List.getD_eq_getElem?_getD] at standing_in ⊢
    cases is : m.cases[place]? with
    | none => simp [is] at standing_in
    | some cases => exact List.mem_of_getElem? is
  rw [premise_is]
  refine (stays.append (more := made.2.inductions.map (·.hypothesis)) (.of_each (fun one among => ?_) ?_)).over
  · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp among
    obtain ⟨place', at_'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨t, t', first, ⟨-, _, field, -, -, field_is, one_made⟩, last⟩ := each.2 place' i at_'
    have field_in := List.mem_of_getElem? field_is
    exact one_made.inside (closed1.sooner fun is => later2 (last is)) (fun one among => .inr (motives one among)) (or_those_key field field_in) (closed1 field.1 field.2 (or_those_key field field_in) (later2 (each.1 (enters.news field field_in).2)))
  · refine Making.motive_inside (fun one among => .inr (.inr (motives one among))) (fun index among => ?_) ?_
    · exact (stays.last.parts.2 index (List.mem_of_mem_drop (indices_is ▸ among))).wider fun id => .inr
    · rw [made_is]
      refine Inside.applied.mpr ⟨(draws.standing _ there _ standing_in).wider fun id at_ => .inr (.inr (scope id at_)), fun value among => ?_⟩
      exact (List.mem_append.mp among).elim (Inside.variables (fun one among => .inr (.inr (params one among))) value) (Inside.variables (fun one among => .inr (or_those_key one among)) value)
rests_on MinorMade.inside
rests_on MinorMade.known
rests_on MotiveMade.inside
end Language.Kernel
