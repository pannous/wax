/- The block made plain names no variable, and is whole in the world its types are declared in; so is each container that stands for a type added. -/
import belonging
import staying
import turned_back
import making_ready
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world larger : World} {types : List Term} {written : WrittenBlock} {names : List String} {ids : List Int} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken}

/-! ### What is made plain names only what was named, and the block's variables -/

/-- A container gives way to the variable that stands for it, at the parameters. -/
theorem Unnests.inside {hypotheses : Hypotheses} {term made : Term} (h : Unnests nesting hypotheses term made) : ∀ {some_ : Int → Prop}, (∀ id ∈ nesting.scope, some_ id) → Inside some_ term → Inside some_ made := by
  have under {some_ : Int → Prop} {key : Int} (all : ∀ id ∈ nesting.scope, some_ id) : ∀ id ∈ nesting.scope, or_this some_ key id := fun id at_ => .inr (all id at_)
  induction h with
  | same => exact fun _ is => is
  | @container key container rest added =>
    intro some_ all is
    refine Inside.applied.mpr ⟨fun id at_ => ?_, fun value among => ?_⟩
    · obtain rfl := List.mem_singleton.mp at_
      exact all _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) added)))
    · rcases List.mem_append.mp among with among | among
      · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
        intro id at_
        obtain rfl := List.mem_singleton.mp at_
        exact all _ (List.mem_append_left _ (List.mem_map_of_mem (f := (·.1)) inside))
      · exact (Inside.applied.mp is).2 value among
  | apply _ _ ih jh => exact fun all is => Inside.pair.mpr ⟨ih all (Inside.pair.mp is).1, jh all (Inside.pair.mp is).2⟩
  | projection owner field _ ih => exact fun all is => ih all is
  | lambda key _ _ _ _ _ ih jh => exact fun all is id at_ => (List.mem_append.mp at_).elim (ih all (Language.Kernel.parts is).1 id) (Inside.enclosed (jh (under all) (Language.Kernel.parts is).2.read) id)
  | pi key _ _ _ _ _ ih jh => exact fun all is id at_ => (List.mem_append.mp at_).elim (ih all (Language.Kernel.parts is).1 id) (Inside.enclosed (jh (under all) (Language.Kernel.parts is).2.read) id)
  | letIn key _ _ _ _ _ _ ih jh kh =>
    intro some_ all is id at_
    rcases List.mem_append.mp at_ with at_ | at_
    · exact (List.mem_append.mp at_).elim (ih all (parts3 is).1 id) (jh all (parts3 is).2.1 id)
    · exact Inside.enclosed (kh (under all) (parts3 is).2.2.read) id at_
rests_on Unnests.inside
/-- The variables of the parameters are bound again, so a case names only the types'. -/
theorem Restated.inside {hypotheses : Hypotheses} {type type' : Term} (h : Restated nesting hypotheses type type') (stays : Stays (· ∈ nesting.keys) nesting.parameters (.bound 0)) (is : Inside (· ∈ nesting.keys) type) : Inside (· ∈ nesting.keys) type' := by
  rcases h with rfl | ⟨made, unnests, rfl, -⟩
  · exact is
  · refine (stays.leading (unnests.inside (fun id at_ => List.mem_append.mp at_) (Inside.placed (fun id at_ => .inr (is id (frees_under at_))) fun value among id at_ => ?_))).over
    obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
    obtain rfl := List.mem_singleton.mp at_
    exact .inl (List.mem_map_of_mem (f := (·.1)) inside)
theorem Nesting.at_inside {levels : List Level} {args : List Term} {declared : Declared} (stays : Stays (· ∈ nesting.keys) nesting.parameters (.bound 0)) (bare : declared.type.frees = []) (all : ∀ arg ∈ args, ∀ key ∈ arg.frees, key ∈ nesting.scope) : Inside (· ∈ nesting.keys) (nesting.at levels args declared) :=
  (stays.leading (Inside.placed (Inside.bare (List.eq_nil_iff_forall_not_mem.mpr fun id at_ => by have := frees_under at_; rw [frees_given, bare] at this; cases this)) fun value among id at_ => List.mem_append.mp (all value among id at_))).over

/-! ### The block -/

theorem Inducted.stays (h : Inducted world names written types nesting made plain frame found taken) {some_ : Int → Prop} : Stays some_ nesting.parameters (.bound 0) := by
  obtain ⟨first, rest, is, opens⟩ := h.opened
  obtain ⟨type, among, same, -⟩ := WrittenBlock.over_type (List.mem_of_getElem? is)
  exact (stays_is.mp (opens.stays (Inside.bare (by rw [same]; exact frees_none (h.whole type among).2.1)))).1
theorem Inducted.inside (whole : world.Whole) (h : Inducted world names written types nesting made plain frame found taken) : ∀ type ∈ made ++ plain, type.type.frees = [] ∧ ∀ case ∈ type.cases, Inside (· ∈ nesting.keys) case := by
  obtain ⟨before, unwound⟩ := h.unwound
  have bare {id : Int} {declared : Declared} (is : world.declared id = some declared) : declared.type.frees = [] := (whole.types _ _ is).names_none
  intro type among
  obtain ⟨place, at_⟩ := List.getElem?_of_mem among
  rcases Nat.lt_or_ge place made.length with low | high
  · rw [List.getElem?_append_left low] at at_
    obtain ⟨old, old_is⟩ : ∃ old, (written.over nesting.types).types[place]? = some old := ⟨_, List.getElem?_eq_getElem (by rw [← unwound.long]; exact low)⟩
    obtain ⟨header, count, each⟩ := unwound.restated place old type old_is at_
    obtain ⟨type', among', same, cases_⟩ := WrittenBlock.over_type (List.mem_of_getElem? old_is)
    refine ⟨by rw [header, same]; exact frees_none (h.whole type' among').2.1, fun case case_in => ?_⟩
    obtain ⟨at_case, case_is⟩ := List.getElem?_of_mem case_in
    obtain ⟨old_case, old_case_is⟩ : ∃ old_case, old.cases[at_case]? = some old_case := ⟨_, List.getElem?_eq_getElem (by rw [← count]; exact (List.getElem?_eq_some_iff.mp case_is).1)⟩
    refine (each at_case old_case case old_case_is case_is).inside h.stays ?_
    obtain ⟨case', case_in', rfl⟩ := cases_ old_case (List.mem_of_getElem? old_case_is)
    refine Inside.placed (Inside.bare (List.eq_nil_iff_forall_not_mem.mpr fun id at_ => by have := frees_under at_; rw [frees_none ((h.whole type' among').2.2.2.2.2 case' case_in').2] at this; cases this)) fun value among id at_ => ?_
    obtain ⟨key, inside, rfl⟩ := List.mem_map.mp among
    obtain rfl := List.mem_singleton.mp at_
    exact List.mem_append_left _ inside
  · have among_plain := at_
    rw [List.getElem?_append_right high] at among_plain
    obtain ⟨one, one_is⟩ : ∃ one, nesting.added[place - made.length]? = some one := ⟨_, List.getElem?_eq_getElem (by rw [← unwound.stood.count]; exact (List.getElem?_eq_some_iff.mp among_plain).1)⟩
    obtain ⟨-, id, levels, args, block, family, declared, is, known, family_in, own, declares, header, count, each⟩ := unwound.stood.copies _ one type one_is among_plain
    obtain ⟨-, id', levels', args', block', is', -, -, all⟩ := unwound.stood.contains one (List.mem_of_getElem? one_is)
    obtain rfl : args = args' := by simpa [Term.arguments_applied, Term.arguments] using congrArg Term.arguments (is.symm.trans is')
    have inside {declared : Declared} (bare : declared.type.frees = []) : Inside (· ∈ nesting.keys) (nesting.at levels args declared) := Nesting.at_inside h.stays bare all
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun key at_key => ?_, fun case case_in => ?_⟩
    · have among_keys : key ∈ nesting.keys := by rw [header] at at_key; exact inside (bare declares) key at_key
      obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, right⟩ := h.licensed.right
      obtain ⟨⟨_, -, headed⟩, -⟩ := right place (type.turned _) (by simp only [Nesting.closing, WrittenBlock.turned, List.getElem?_map, at_]; rfl)
      exact headed.without key (by rw [h.framed.1]; exact among_keys) at_key
    · obtain ⟨at_case, case_is⟩ := List.getElem?_of_mem case_in
      obtain ⟨old, old_is⟩ : ∃ old, family.cases[at_case]? = some old := ⟨_, List.getElem?_eq_getElem (by rw [← count]; exact (List.getElem?_eq_some_iff.mp case_is).1)⟩
      obtain ⟨made', declares', restated, -⟩ := each at_case old case old_is case_is
      exact restated.inside h.stays (inside (bare declares'))
rests_on Inducted.inside
end Language.Kernel
