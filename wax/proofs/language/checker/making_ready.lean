/- What `making` gives, as what the making of each recursor asks for. -/
import making_settled
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {own : Nat → Bool} {before : State} {block : Block} {levels : List Level} {names : List String} {plain : WrittenBlock} {nested : List Term} {counts : List Nat} {anywhere : Bool} {found : List (List CaseFound)} {f : Nat}
  {types : List Term} {s : Site} {m : Making} {news : List Int} {adds : List StandIn} {made : List (List (Term × Minor))} {R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {keys : List Int} {values slots : List Value} {objects : List Object}

/-! ### The variables that stand for the containers -/

/-- What stands for the added types is in the scope, each type's variable and those of its cases, and nothing else is. -/
theorem scope_is {base : Making} {id : Int} (is : base.containers = adds.flatMap (·.containers)) : id ∈ base.scope ↔ ∃ one ∈ adds, id = one.key ∨ id ∈ one.cases := by
  simp only [Making.scope, is, List.map_flatMap, List.mem_flatMap, StandIn.containers, List.map_cons, List.mem_cons, List.mem_map, List.mem_mapIdx]
  refine exists_congr fun one => and_congr_right fun _ => or_congr_right ⟨?_, fun among => ?_⟩
  · rintro ⟨_, ⟨place, low, rfl⟩, rfl⟩; exact List.getElem_mem low
  · obtain ⟨place, low, rfl⟩ := List.mem_iff_getElem.mp among
    exact ⟨_, ⟨place, low, rfl⟩, rfl⟩
/-- The containers, each one of those the block was given for. -/
theorem AllMade.container (h : AllMade world own before block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects) : m.containers = adds.flatMap (·.containers) ∧ ∀ one ∈ m.containers, one.2.is ∈ nested := by
  have is : m.containers = adds.flatMap (·.containers) := by rw [h.is]; rfl
  refine ⟨is, fun one among => ?_⟩
  obtain ⟨_, _, _, _, -, -, chain, -⟩ := h.bound
  obtain ⟨add, inside, one_in⟩ := List.mem_flatMap.mp (is ▸ among)
  obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨_, _, -, ⟨-, nested_is, -⟩, -⟩ := (chain.each StoodIn.grows).2 place add at_
  have : one.2.is = add.is := by
    rcases List.mem_cons.mp one_in with rfl | one_in
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.mp one_in; rfl
  exact this ▸ List.mem_of_getElem? nested_is

/-- What all of them bind may name, and that it is known. -/
structure Grounded (world : World) (types : List Term) (m : Making) (block : WrittenBlock) : Prop where
  draws : m.Draws block
  closed : Closed (typedBy types) (· ∈ m.scope)
  typed : ∀ key ∈ m.scope, ∃ type, typedBy types key = some type
  stood : (∀ type ∈ m.types, m.Stood type) ∧ ∀ cases ∈ m.cases, ∀ case ∈ cases, m.Stood case
theorem AllMade.grounded (h : AllMade world own before block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects)
    (headers : ∀ type ∈ plain.types, type.type.frees = []) (cases : ∀ type ∈ plain.types, ∀ case ∈ type.cases, case.frees = []) : Grounded world types m (plain.stood m.types) := by
  obtain ⟨types1, types2, types3, types4, first, later2, chain, later4, binds⟩ := h.bound
  obtain ⟨types5, types6, later5, later6, later7⟩ := binds.grows
  have each := chain.each StoodIn.grows
  have last : Later (typedBy types3) (typedBy types) := fun is => later7 (later6 (later5 (later4 is)))
  have scope {id : Int} := scope_is (id := id) h.container.1
  have types_is : m.types = (block.families.map fun family => Term.constant family.id levels) ++ news.map .free := by rw [h.is]; rfl
  have cases_is : m.cases = block.families.map (·.standing levels) ++ adds.map (·.cases.map .free) := by rw [h.is]; rfl
  have stood_is : (sharing_from block levels anywhere news adds).types = m.types := by rw [h.is]
  rw [stood_is] at chain each
  have news_in : ∀ id ∈ news, id ∈ m.scope := fun id among => by
    obtain ⟨place, low, rfl⟩ := List.mem_iff_getElem.mp among
    have low' : place < adds.length := by have := h.count; omega
    obtain ⟨_, _, -, ⟨key, -⟩, -⟩ := each.2 place _ (List.getElem?_eq_getElem low')
    rw [List.getElem?_eq_getElem low] at key
    exact scope.mpr ⟨_, List.getElem_mem low', .inl (Option.some.inj key)⟩
  have types_in : ∀ type ∈ m.types, Inside (· ∈ m.scope) type := fun type among => by
    rcases List.mem_append.mp (types_is ▸ among) with among | among
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact .bare rfl
    · obtain ⟨id, inside, rfl⟩ := List.mem_map.mp among
      exact fun other at_ => List.mem_singleton.mp at_ ▸ news_in id inside
  have cases_in : ∀ type ∈ (plain.stood m.types).types, ∀ case ∈ type.cases, Inside (· ∈ m.scope) case := fun type among case inside => by
    obtain ⟨written, from_, rfl⟩ := List.mem_map.mp among
    obtain ⟨other, from_', rfl⟩ := List.mem_map.mp inside
    exact Inside.placed (fun id at_ => by have := frees_under at_; rw [cases written from_ other from_'] at this; cases this) types_in
  have draws : m.Draws (plain.stood m.types) := by
    refine ⟨types_in, fun all among case inside => ?_, fun type among => ?_, cases_in⟩
    · rcases List.mem_append.mp (cases_is ▸ among) with among | among
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; exact .bare rfl
      · obtain ⟨one, one_in, rfl⟩ := List.mem_map.mp among
        obtain ⟨id, id_in, rfl⟩ := List.mem_map.mp inside
        exact fun other at_ => List.mem_singleton.mp at_ ▸ scope.mpr ⟨one, one_in, .inr id_in⟩
    · obtain ⟨written, from_, rfl⟩ := List.mem_map.mp among
      exact headers written from_
  have known : ∀ id ∈ m.scope, ∃ type, typedBy types id = some type ∧ Inside (· ∈ m.scope) type := fun id among => by
    obtain ⟨one, one_in, is⟩ := scope.mp among
    obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp one_in
    obtain ⟨t, t', to, ⟨key, -, type, type_is, -, inner⟩, from_⟩ := each.2 place one at_
    rcases is with rfl | is
    · obtain ⟨-, header, header_is, known⟩ := (Supposes.known first).2 place _ key
      obtain ⟨written, written_in, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? header_is)
      exact ⟨_, last (each.1 (later2 known)), .bare (headers written (List.mem_of_mem_drop written_in))⟩
    · obtain ⟨at', is'⟩ := List.mem_iff_getElem?.mp is
      obtain ⟨-, case, case_is, known⟩ := (Supposes.known inner).2 at' id is'
      exact ⟨case, last (from_ known), cases_in type (List.mem_of_mem_drop (List.mem_of_getElem? type_is)) case (List.mem_of_getElem? case_is)⟩
  have free_stood {key : Int} (among : key ∈ m.scope) : m.Stood (.free key) := by
    obtain ⟨⟨_, container⟩, inside, rfl⟩ := List.mem_map.mp among
    exact .inr ⟨_, container, rfl, inside⟩
  refine ⟨draws, fun id type among is => ?_, fun id among => let ⟨type, is, _⟩ := known id among; ⟨type, is⟩, fun type among => ?_, fun all among case inside => ?_⟩
  · obtain ⟨other, is', inside⟩ := known id among
    cases is.symm.trans is'; exact inside
  · rcases List.mem_append.mp (types_is ▸ among) with among | among
    · obtain ⟨family, _, rfl⟩ := List.mem_map.mp among; exact .inl ⟨_, _, rfl⟩
    · obtain ⟨id, inside, rfl⟩ := List.mem_map.mp among; exact free_stood (news_in id inside)
  · rcases List.mem_append.mp (cases_is ▸ among) with among | among
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; exact .inl ⟨_, _, rfl⟩
    · obtain ⟨one, one_in, rfl⟩ := List.mem_map.mp among
      obtain ⟨id, id_in, rfl⟩ := List.mem_map.mp inside
      exact free_stood (scope.mpr ⟨one, one_in, .inr id_in⟩)
rests_on AllMade.grounded

/-! ### For the recursors -/

/-- The containers at the parameters begin with a constant. -/
def Contained_all (nested : List Term) (parameters : Nat) : Prop := ∀ one ∈ nested, ∀ given : List Term, given.length = parameters → ∃ id levels, (one.given_all given).head = .constant id levels
theorem AllMade.recurring (h : AllMade world own before block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects) (ground : Grounded world types m (plain.stood m.types))
    (standing_fits : ∀ family ∈ block.families, ∀ case ∈ family.cases, Fit world [] 0 (.constant case.id levels)) (contains : Contained_all nested m.parameters.length) {recursor_names : List String} {ids : List Int} (long : ids.length = m.types.length) (free : world.Room ids recursor_names) :
    Recurring world types (m.filled made) (plain.stood m.types) made recursor_names ids ∧ Stays (· ∈ m.scope) (m.filled made).shared (.bound 0) := by
  have shares := h.shares
  have ground := ground
  obtain ⟨types1, types2, types3, types4, first, later2, chain, later4, binds⟩ := h.bound
  have each := chain.each StoodIn.grows
  have cases_is : (sharing_from block levels anywhere news adds).cases = block.families.map (·.standing levels) ++ adds.map (·.cases.map .free) := rfl
  have base_types : (sharing_from block levels anywhere news adds).types = m.types := by rw [h.is]
  have base_cases : (sharing_from block levels anywhere news adds).cases = m.cases := by rw [h.is]
  have base_containers : (sharing_from block levels anywhere news adds).containers = m.containers := by rw [h.is]
  have base_scope : (sharing_from block levels anywhere news adds).scope = m.scope := by simp only [Making.scope, base_containers]
  have fits : ∀ cases ∈ (sharing_from block levels anywhere news adds).cases, ∀ case ∈ cases, Fit world types4 0 case := fun all among case inside => by
    rcases List.mem_append.mp (cases_is ▸ among) with among | among
    · obtain ⟨family, from_, rfl⟩ := List.mem_map.mp among
      obtain ⟨other, from_', rfl⟩ := List.mem_map.mp inside
      exact (standing_fits family from_ other from_').anywhere _
    · obtain ⟨one, from_, rfl⟩ := List.mem_map.mp among
      obtain ⟨id, from_', rfl⟩ := List.mem_map.mp inside
      obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp from_
      obtain ⟨_, _, -, ⟨-, -, _, -, -, inner⟩, last⟩ := each.2 place one at_
      obtain ⟨at', is'⟩ := List.mem_iff_getElem?.mp from_'
      obtain ⟨-, type, -, known⟩ := (Supposes.known inner).2 at' id is'
      exact ⟨type, later4 (last known)⟩
  have made_is : { sharing_from block levels anywhere news adds with parameters := m.parameters, motives := m.motives } = m := h.is.symm
  refine ⟨⟨?_, fun rows among one inside => ?_, free, ground.stood.1, fun one among given count => ?_, ?_⟩, ?_⟩
  · rw [Making.filled_shared]; exact binds.shared_known fits
  · refine ⟨(binds.cases_known fits rows among one inside).1, ?_⟩
    obtain ⟨place, row⟩ := List.mem_iff_getElem?.mp among
    obtain ⟨at_, is⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨_, _, -, -, one_made, -⟩ := binds.at_case row is
    rw [made_is] at one_made
    obtain ⟨_, _, facts, standing, _, _, _, -, -, -, standing_is, value_is, -, -, -, -, inductions, -⟩ := one_made
    refine ⟨fun i i_in => ?_, standing, ?_, value_is⟩
    · obtain ⟨place', at'⟩ := List.mem_iff_getElem?.mp i_in
      obtain ⟨_, _, -, ⟨-, _, _, -, -, -, _, _, _, -, -, -, -, -, -, of_low, -⟩, -⟩ := (inductions.each Hypothesized.grows).2 place' i at'
      exact long ▸ of_low
    · have inside := List.mem_of_getElem? standing_is
      rw [List.getD_eq_getElem?_getD] at inside
      cases is : m.cases[place]? with
      | none => simp [is] at inside
      | some cases => exact ground.stood.2 cases (List.mem_of_getElem? is) standing (by simpa [is] using inside)
  · exact contains _ (h.container.2 one among) given count
  · have count := binds.motives; rw [base_types] at count; exact count.trans shares.long.symm
  · rw [Making.filled_shared, ← base_scope]
    exact binds.stays (ground.draws.seen base_types base_cases base_containers |> fun d => by rw [base_types]; exact d) (by rw [base_scope]; exact ground.closed) fits
rests_on AllMade.recurring
end Language.Kernel
