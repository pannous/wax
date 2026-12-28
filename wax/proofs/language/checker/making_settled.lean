/- A block's making as a whole: what the recursors share is known and named in order, and what is turned back names no variable. -/
import making_known
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types types' : List Term} {m : Making} {block : WrittenBlock} {counts : List Nat} {found : List (List CaseFound)} {some_ : Int → Prop} {level : Level} {made : List (List (Term × Minor))} {parameters motives : List (Int × Term)}

/-- The making with what is asked for at each case. -/
def Making.filled (m : Making) (made : List (List (Term × Minor))) : Making := { m with minors := made.map (·.map Prod.snd) }
theorem Making.filled_shared : (m.filled made).shared = m.parameters ++ m.motives ++ made.flatten.map (·.2.premise) := by
  simp only [Making.shared, Making.filled, ← List.map_flatten, List.map_map]; rfl

theorem MinorsAt.grows {place : Nat} {before after : List Term} {rows : List (Term × Minor)} (h : MinorsAt world m block found place before after rows) : Later (typedBy before) (typedBy after) := h.1
theorem MotiveAt.grows {place : Nat} {before after : List Term} {motive : Int × Term} (h : MotiveAt world m block counts level place before after motive) : Later (typedBy before) (typedBy after) := h.1
theorem BindersMade.grows (h : BindersMade world types m block counts level found parameters motives made types') : ∃ types1 types2, Later (typedBy types) (typedBy types1) ∧ Later (typedBy types1) (typedBy types2) ∧ Later (typedBy types2) (typedBy types') := by
  obtain ⟨types1, types2, _, _, -, -, -, -, first, chain, chains⟩ := h.parts
  exact ⟨types1, types2, first, (chain.each MotiveAt.grows).1, (chains.each MinorsAt.grows).1⟩
/-- Each case, at the place it was made. -/
theorem BindersMade.at_case (h : BindersMade world types m block counts level found parameters motives made types') {place at_ : Nat} {rows : List (Term × Minor)} {one : Term × Minor} (row : made[place]? = some rows) (is : rows[at_]? = some one) :
    ∃ t t', Later (typedBy types) (typedBy t) ∧ (∀ binder ∈ parameters ++ motives, typedBy t binder.1 = some binder.2) ∧ MinorMade world { m with parameters, motives } block found place at_ t t' one ∧ Later (typedBy t') (typedBy types') := by
  obtain ⟨types1, types2, _, _, -, enters, -, -, first, chain, chains⟩ := h.parts
  have each := chain.each MotiveAt.grows
  obtain ⟨a, a', to_a, ⟨-, inner, -⟩, from_a⟩ := (chains.each MinorsAt.grows).2 place rows row
  obtain ⟨b, b', to_b, ⟨-, one_made⟩, from_b⟩ := (inner.each fun step => step.1).2 at_ one is
  refine ⟨b, b', fun is => to_b (to_a (each.1 (first is))), fun binder among => to_b (to_a ?_), one_made, fun is => from_a (from_b is)⟩
  rcases List.mem_append.mp among with among | among
  · exact each.1 (enters.news binder among).2
  · obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp among
    obtain ⟨_, _, -, ⟨-, _, _, _, _, -, -, -, -, -, -, -, known, -⟩, last⟩ := each.2 place binder at_
    exact last known
theorem BindersMade.cases_known (h : BindersMade world types m block counts level found parameters motives made types') (standing_fits : ∀ cases ∈ m.cases, ∀ case ∈ cases, Fit world types 0 case) : ∀ rows ∈ made, ∀ one ∈ rows, CaseKnown world types' one ∧ typedBy types' one.2.premise.1 = some one.2.premise.2 := by
  intro rows among one inside
  obtain ⟨place, row⟩ := List.mem_iff_getElem?.mp among
  obtain ⟨at_, is⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨t, t', first, known, one_made, last⟩ := h.at_case row is
  have := (one_made.known (fun binder at_ => ⟨_, known binder (List.mem_append_left _ at_)⟩) (fun cases at_ case at_' => (standing_fits cases at_ case at_').still first)).still last
  exact ⟨this, this.premise⟩
/-- The shared binders are known. -/
theorem BindersMade.shared_known (h : BindersMade world types m block counts level found parameters motives made types') (standing_fits : ∀ cases ∈ m.cases, ∀ case ∈ cases, Fit world types 0 case) : Knows_all types' (parameters ++ motives ++ made.flatten.map (·.2.premise)) := by
  intro one among
  obtain ⟨types1, types2, _, _, -, enters, -, -, first, chain, chains⟩ := h.parts
  have each := chain.each MotiveAt.grows
  have last : Later (typedBy types2) (typedBy types') := (chains.each MinorsAt.grows).1
  rcases List.mem_append.mp among with among | among
  · rcases List.mem_append.mp among with among | among
    · exact last (each.1 (enters.news one among).2)
    · obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp among
      obtain ⟨_, _, -, ⟨-, _, _, _, _, -, -, -, -, -, -, -, known, -⟩, later⟩ := each.2 place one at_
      exact last (later known)
  · obtain ⟨case, inside, rfl⟩ := List.mem_map.mp among
    obtain ⟨rows, row_in, case_in⟩ := List.mem_flatten.mp inside
    exact (h.cases_known standing_fits rows row_in case case_in).2
/-- They name no more than those before them and what stands for the containers. -/
theorem BindersMade.stays (h : BindersMade world types m block counts level found parameters motives made types') (draws : m.Draws block) (closed : Closed (typedBy types') (· ∈ m.scope)) (standing_fits : ∀ cases ∈ m.cases, ∀ case ∈ cases, Fit world types 0 case) :
    Stays (· ∈ m.scope) (parameters ++ motives ++ made.flatten.map (·.2.premise)) (.bound 0) := by
  have nothing {some_ : Int → Prop} : Inside some_ (.bound 0) := fun id at_ => by simp [Term.frees] at at_
  have known := h.shared_known standing_fits
  obtain ⟨types1, types2, first, rest, first_is, enters, -, -, -, chain, -⟩ := h.parts
  have each := chain.each MotiveAt.grows
  have params := (enters.stays (.bare (draws.headers first (List.mem_of_getElem? first_is))) : Stays (· ∈ m.scope) parameters rest)
  have both := params.append (more := motives) (other := .bound 0) (.of_each (fun motive among => by
    obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp among
    obtain ⟨_, _, -, ⟨-, one_made⟩, -⟩ := each.2 place motive at_
    exact one_made.inside (draws.seen rfl rfl rfl) (fun id => .inr) or_those_key) nothing)
  have closed2 := both.closed closed fun one among => known one (List.mem_append_left _ among)
  refine both.append (.of_each (fun one among => ?_) nothing)
  obtain ⟨case, inside, rfl⟩ := List.mem_map.mp among
  obtain ⟨rows, row_in, case_in⟩ := List.mem_flatten.mp inside
  obtain ⟨place, row⟩ := List.mem_iff_getElem?.mp row_in
  obtain ⟨at_, is⟩ := List.mem_iff_getElem?.mp case_in
  obtain ⟨t, t', -, -, one_made, last⟩ := h.at_case row is
  exact one_made.inside (draws.seen rfl rfl rfl) (closed2.sooner last) (fun id => .inr) (fun one among => or_those_key one (List.mem_append_left _ among)) (fun one among => or_those_key one (List.mem_append_right _ among))
/-- The type of a recursor names no variable. -/
theorem RecursorMade.closed {cases_ : List (Term × Minor)} {names : List String} {ids : List Int} {k : Bool} {place : Nat} {type : Term} {facts : Recursor} {types0 : List Term} (h : RecursorMade world m block counts cases_ names ids k place types0 types type facts)
    (draws : m.Draws block) (bare : ∀ one ∈ m.containers, one.2.is.frees = []) (stays : Stays (· ∈ m.scope) m.shared (.bound 0)) : type.frees = [] := by
  obtain ⟨_, indices, major, enters, -, -, -, -, turns, -⟩ := h.given
  have params : ∀ one ∈ m.parameters, or_those (· ∈ m.scope) m.shared one.1 := fun one among => or_those_key one (by simp [Making.shared, among])
  obtain ⟨rest, of_indices⟩ := enters.stays (some_ := or_those (· ∈ m.scope) m.shared) draws params
  have all := (stays.append (Making.major_stays (place := place) (major := major) (other := m.motive place (variables_of indices) (.free major)) of_indices draws (fun id => .inr) params
    (Making.motive_inside (fun one among => .inr (or_those_key one (by simp [Making.shared, among]))) (.variables fun one among => or_those_key one (List.mem_append_left _ among)) fun id at_ => by cases List.mem_singleton.mp at_; exact .inl (by simp)))).over (function := false)
  rw [← List.append_assoc] at all
  exact List.eq_nil_iff_forall_not_mem.mpr fun id at_ => turns.inside bare (some_ := fun _ => False) (all.wider fun id => .inl) id at_
rests_on BindersMade.stays
rests_on RecursorMade.closed
end Language.Kernel
