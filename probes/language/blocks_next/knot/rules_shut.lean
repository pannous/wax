/- A recursor's rules name no variable: each is a function of what all the rules bind and of its case's fields, and what stands for a container is turned back. -/
import making_ready
import recursors_told
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types types' : List Term} {m : Making} {block : WrittenBlock} {counts : List Nat} {found : List (List CaseFound)} {some_ : Int → Prop} {level : Level} {made : List (List (Term × Minor))} {parameters motives : List (Int × Term)} {ids : List Int} {names : List String}

theorem InductionMade.built_inside {larger : Making} {field : Int × Term} {one : Induction} (h : InductionMade world types m field types' one) (closed : Closed (typedBy types') some_) (shared : ∀ one ∈ larger.shared, some_ one.1) (key : some_ field.1) (is : Inside some_ field.2) : Inside some_ (larger.built ids names one) := by
  obtain ⟨types1, rest, given, -, later, named, -, -, -, -, rest_is, indices_is, -, -, -, -, -, stays⟩ := h
  have stays := stays some_ (closed.sooner later) is
  refine (stays.leading (Inside.applied.mpr ⟨.bare rfl, fun value among => ?_⟩)).over
  rcases List.mem_append.mp among with among | among
  · rcases List.mem_append.mp among with among | among
    · exact Inside.variables (fun one among => .inr (shared one among)) value among
    · exact (Inside.applied.mp (rest_is ▸ stays.last)).2 value (List.mem_of_mem_drop (indices_is ▸ among))
  · obtain rfl := List.mem_singleton.mp among
    refine Inside.applied.mpr ⟨fun id at_ => ?_, .variables or_those_key⟩
    cases List.mem_singleton.mp at_; exact .inr (named ▸ key)
theorem MinorMade.rule_inside {larger : Making} {final : List Term} {place at_ : Nat} {made : Term × Minor} (h : MinorMade world m block found place at_ types types' made) (final_is : Later (typedBy types') (typedBy final)) (draws : m.Draws block) (scope : ∀ id ∈ m.scope, some_ id) (stays : Stays some_ larger.shared (.bound 0)) (closed : Closed (typedBy final) some_)
    (known : ∀ one ∈ larger.shared, typedBy final one.1 = some one.2) (params : ∀ one ∈ m.parameters, one ∈ larger.shared) (premise : made.2.premise ∈ larger.shared) : Inside some_ (larger.rule ids names made.2) := by
  obtain ⟨type, case, facts, standing, types1, types2, rest, type_is, case_is, -, -, -, enters, -, -, -, chain, -, -, later2, -, -, -, -⟩ := h
  have each := chain.each Hypothesized.grows
  have closed0 := stays.closed closed known
  have fields : Stays (or_those some_ larger.shared) made.2.fields rest := enters.stays (Making.within_inside ((draws.cases type (List.mem_of_getElem? type_is) case (List.mem_of_getElem? case_is)).wider fun id at_ => .inr (scope id at_)) fun one among => or_those_key one (params one among))
  have closed1 := fields.closed closed0 fun one among => final_is (later2 (each.1 (enters.news one among).2))
  refine (stays.append (fields.leading (Inside.applied.mpr ⟨fun id at_ => ?_, fun value among => ?_⟩))).over
  · cases List.mem_singleton.mp at_; exact .inr (or_those_key _ premise)
  · rcases List.mem_append.mp among with among | among
    · exact Inside.variables or_those_key value among
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp among
      obtain ⟨place', at_'⟩ := List.mem_iff_getElem?.mp inside
      obtain ⟨t, t', first, ⟨-, _, field, -, -, field_is, one_made⟩, last⟩ := each.2 place' i at_'
      have field_in := List.mem_of_getElem? field_is
      exact one_made.built_inside (closed1.sooner fun is => final_is (later2 (last is))) (fun one among => .inr (or_those_key one among)) (or_those_key field field_in) (closed1 field.1 field.2 (or_those_key field field_in) (final_is (later2 (each.1 (enters.news field field_in).2))))
rests_on MinorMade.rule_inside
/-- A rule made for a case of the block names no variable once it is turned back. -/
theorem AllMade.rule_closed {own : Nat → Bool} {before : State} {block : Block} {levels : List Level} {plain : WrittenBlock} {nested : List Term} {anywhere : Bool} {f : Nat} {s : Site} {news : List Int} {adds : List StandIn} {R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {keys : List Int} {values slots : List Value} {objects : List Object} {names' : List String}
    (h : AllMade world own before block levels names' plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects) (ground : Grounded world types m (plain.stood m.types)) (nested_bare : ∀ one ∈ nested, one.frees = [])
    (stays : Stays (· ∈ m.scope) (m.filled made).shared (.bound 0)) (known : Knows_all types (m.filled made).shared) {rows : List (Term × Minor)} {one : Term × Minor} (among : rows ∈ made) (inside : one ∈ rows) {hypotheses : Hypotheses} {rule : Term}
    (turns : (m.filled made).Turns world hypotheses ((m.filled made).rule ids names one.2) rule) : rule.frees = [] := by
  obtain ⟨types1, types2, types3, types4, -, -, -, -, binds⟩ := h.bound
  obtain ⟨place, row⟩ := List.mem_iff_getElem?.mp among
  obtain ⟨at_, is⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨t, t', -, -, one_made, last⟩ := binds.at_case row is
  have made_is : { sharing_from block levels anywhere news adds with parameters := m.parameters, motives := m.motives } = m := h.is.symm
  have stood_is : (sharing_from block levels anywhere news adds).types = m.types := by rw [h.is]
  rw [made_is, stood_is] at one_made
  have shared_is := Making.filled_shared (m := m) (made := made)
  have all : Inside (· ∈ m.scope) ((m.filled made).rule ids names one.2) :=
    one_made.rule_inside last ground.draws (fun _ is => is) stays ground.closed known (fun one among => by rw [shared_is]; simp [among]) (by rw [shared_is]; exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatten_of_mem among inside)))
  exact List.eq_nil_iff_forall_not_mem.mpr fun id at_ => turns.inside (fun one among => nested_bare _ (h.container.2 one among)) (some_ := fun _ => False) (all.wider fun id => .inl) id at_
rests_on AllMade.rule_closed
end Language.Kernel
