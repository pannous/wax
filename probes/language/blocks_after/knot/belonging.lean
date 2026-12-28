/- What a block that was checked declares belongs together: the world with its types and cases is whole. -/
import grown
import declared_block
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {world larger : World} {written : WrittenBlock} {names : List String} {ids : List Int} {indices : List Nat} {found : List (List CaseFound)} {taken plain : Bool}

/-! ### Its declarations with their ids -/

/-- A type with its block, then its cases, each under its id. -/
def Family.added (names : List String) (type : Term) (block : Block) (family : Family) : List (Int × Entry) :=
  (family.id, ⟨names, type, .postulate⟩, some block) :: family.cases.map fun case => (case.id, ⟨names, case.type, .case family.id case.fields⟩, none)
def WrittenBlock.groups (written : WrittenBlock) (names : List String) (ids : List Int) (indices : List Nat) (found : List (List CaseFound)) (plain : Bool) : List (List (Int × Entry)) :=
  written.types.mapIdx fun at_ type => (written.family names ids indices found at_ type).added names type.type (written.block names ids indices found plain)
def WrittenBlock.added (written : WrittenBlock) (names : List String) (ids : List Int) (indices : List Nat) (found : List (List CaseFound)) (plain : Bool) : List (Int × Entry) := (written.groups names ids indices found plain).flatten
def WrittenBlock.entries (written : WrittenBlock) (names : List String) (ids : List Int) (indices : List Nat) (found : List (List CaseFound)) (plain : Bool) : List Entry := (written.added names ids indices found plain).map (·.2)
theorem WrittenBlock.entries_declare : (written.entries names ids indices found plain).map (·.1) = (written.declarations names ids indices found).flatten := by
  simp only [entries, added, groups, declarations, List.map_map, List.map_flatten]
  congr 1
  refine List.ext_getElem? fun place => ?_
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  congr 1; funext type
  simp [Family.added, Family.declarations]
theorem WrittenBlock.added_long : ∀ place ≤ written.types.length, (((written.groups names ids indices found plain).take place).flatten).length = written.first place := by
  intro place low
  induction place with
  | zero => simp [first]
  | succ place ih =>
    have is := List.getElem?_eq_getElem (show place < written.types.length by omega)
    rw [first_next is, List.take_add_one, List.flatten_append, List.length_append, ih (by omega)]
    simp [groups, List.getElem?_mapIdx, is, Family.added, family]; omega
/-- The ids given are those of the types and the cases in turn. -/
theorem WrittenBlock.added_ids (enough : ids.length = written.first written.types.length) : (written.added names ids indices found plain).map (·.1) = ids := by
  have upto : ∀ place ≤ written.types.length, (((written.groups names ids indices found plain).take place).flatten).map (·.1) = ids.take (written.first place) := by
    intro place low
    induction place with
    | zero => simp [first]
    | succ place ih =>
      have is := List.getElem?_eq_getElem (show place < written.types.length by omega)
      have within := first_within is
      rw [first_next is, List.take_add_one (l := written.groups names ids indices found plain), List.take_add, List.flatten_append, List.map_append, ih (by omega)]
      congr 1
      simp only [groups, List.getElem?_mapIdx, is, Option.map_some, Option.toList_some, List.flatten_singleton, Family.added, List.map_cons, List.map_map, family]
      refine List.ext_getElem? fun at_ => ?_
      rcases at_ with _ | at_
      · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]; simp [List.getElem?_eq_getElem (show written.first place < ids.length by omega)]
      · by_cases low : at_ < written.types[place].cases.length
        · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          simp [List.getElem?_mapIdx, List.getElem?_eq_getElem low, List.getElem?_eq_getElem (show written.first place + (at_ + 1) < ids.length by omega), Nat.add_comm 1 at_]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have all := upto _ (Nat.le_refl _)
  rwa [List.take_of_length_le (by simp [groups]), ← enough, List.take_length] at all
theorem WrittenBlock.added_is (enough : ids.length = written.first written.types.length) : ids.zip (written.entries names ids indices found plain) = written.added names ids indices found plain := by
  have ids_is := added_ids (names := names) (indices := indices) (found := found) (plain := plain) enough
  generalize h : written.added names ids indices found plain = added at ids_is
  rw [entries, h, ← ids_is]
  clear h ids_is
  induction added with
  | nil => rfl
  | cons _ _ ih => simp [ih]
rests_on WrittenBlock.added_is
/-- Each is a type of the block or one of its cases. -/
theorem WrittenBlock.added_among {one : Int × Entry} : one ∈ written.added names ids indices found plain ↔ ∃ place type, written.types[place]? = some type ∧ one ∈ (written.family names ids indices found place type).added names type.type (written.block names ids indices found plain) := by
  simp only [added, List.mem_flatten]
  constructor
  · rintro ⟨group, among, is⟩
    obtain ⟨place, at_⟩ := List.getElem?_of_mem among
    obtain ⟨type, type_is, rfl⟩ := by simpa [groups, List.getElem?_mapIdx] using at_
    exact ⟨place, type, type_is, is⟩
  · rintro ⟨place, type, type_is, is⟩
    exact ⟨_, List.mem_of_getElem? (i := place) (by simp [groups, List.getElem?_mapIdx, type_is]), is⟩
/-- What has no block with it is a case. -/
theorem WrittenBlock.added_marks : (written.added names ids indices found plain).map (·.2.2.isSome) = WrittenBlock.marks written.types := by
  simp only [added, groups, marks, List.map_flatten]
  congr 1
  refine List.ext_getElem? fun place => ?_
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  congr 1; funext type
  simp only [Function.comp_apply, Family.added, List.map_cons, List.map_map, Option.isSome_some, List.cons.injEq, true_and]
  refine List.ext_getElem? fun at_ => ?_
  simp only [List.getElem?_map, family, List.getElem?_mapIdx, Option.map_map]
  congr 1
/-- Types of one id are one type. -/
theorem WrittenBlock.first_apart (enough : ids.length = written.first written.types.length) (apart : ids.Nodup) {one other : Nat} {type type' : WrittenType} (is : written.types[one]? = some type) (is' : written.types[other]? = some type')
    (same : ids.getD (written.first one) 0 = ids.getD (written.first other) 0) : one = other := by
  have low := first_within is
  have low' := first_within is'
  have firsts : written.first one = written.first other := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at same
    exact (List.getElem_inj apart).mp same
  rcases Nat.lt_trichotomy one other with less | same | less
  · have := first_grows (written := written) less; rw [first_next is] at this; omega
  · exact same
  · have := first_grows (written := written) less; rw [first_next is'] at this; omega

/-! ### Their types -/

theorem Term.holdsFree_under {term : Term} : ∀ {count}, term.holdsFree = false → (term.under count).holdsFree = false := by
  induction term with
  | pi _ _ _ ih => intro count h; cases count with
    | zero => exact h
    | succ count => simp only [Term.holdsFree, Bool.or_eq_false_iff] at h; exact ih h.2
  | _ => intro count h; cases count <;> exact h
/-- A case that is a type over variables for the block's types is one over their constants, where these are declared. -/
theorem Typing.given {types : List Term} {case : Term} {keys : List Int} {constants : List Term} (h : Typing world names types (written.given case (keys.map .free))) (closed : case.holdsFree = false) (long : keys.length = written.types.length) (long' : constants.length = written.types.length) (within : world.Within larger)
    (each : ∀ constant ∈ constants, Fit larger [] 0 constant ∧ constant.Founded larger) : Fit larger [] 0 (written.given case constants) ∧ (written.given case constants).Founded larger := by
  obtain ⟨⟨_, _, typed, _⟩, fits, -⟩ := h
  have founded : (case.under written.types.length).Founded world := typed.founded.of_placed
  have fits := (fits.unplaced_all.bare (Term.holdsFree_under closed)).wider within founded
  refine ⟨Fit.placed (fun constant among => (each constant among).1) (by simpa [long, long'] using fits), fun part among => ?_⟩
  rcases Term.named_placed among with among | ⟨constant, here, among⟩
  · exact founded.wider within part among
  · exact (each constant here).2 part among
rests_on Typing.given

/-! ### Together -/

/-- What was let in belongs together in any world that has it. -/
theorem Inducted.belongs {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {taken : Taken} (h : Inducted world names written types nesting made plain frame found taken) (enough : ids.length = written.first written.types.length)
    (within : world.Within larger) (added : world.Added (written.added names ids frame.indices found taken.plain) larger) : Belongs names (written.added names ids frame.indices found taken.plain) larger := by
  have apart : ids.Nodup := by have := added.apart; rwa [WrittenBlock.added_ids enough] at this
  have long : nesting.types.length = written.types.length := by
    obtain ⟨_, unwound⟩ := h.unwound; simpa [WrittenBlock.over, WrittenBlock.turned] using unwound.stood.long
  have header_in {place : Nat} {type : WrittenType} (is : written.types[place]? = some type) : ((ids.getD (written.first place) 0, ⟨names, type.type, .postulate⟩, some (written.block names ids frame.indices found taken.plain)) : Int × Entry) ∈ written.added names ids frame.indices found taken.plain :=
    WrittenBlock.added_among.mpr ⟨place, type, is, List.mem_cons_self⟩
  have constants_long : (written.constants names ids).length = written.types.length := by simp [WrittenBlock.constants]
  have constants_fit : ∀ constant ∈ written.constants names ids, Fit larger [] 0 constant ∧ constant.Founded larger := by
    intro constant among
    obtain ⟨place, low, rfl⟩ := List.mem_map.mp among
    have known := (added.here _ (header_in (List.getElem?_eq_getElem (List.mem_range.mp low)))).1
    refine ⟨fun declared is => ?_, fun part among => ?_⟩
    · rw [known] at is; cases is; simp
    · obtain rfl : part = _ := List.mem_singleton.mp among; exact ⟨_, known⟩
  have case_fits {type : WrittenType} (among : type ∈ written.types) {case : Term} (case_in : case ∈ type.cases) : Fit larger [] 0 (written.given case (written.constants names ids)) ∧ (written.given case (written.constants names ids)).Founded larger :=
    Typing.given (h.typing (type.turned (written.given · (nesting.types.map .free))) (List.mem_map_of_mem among) _ (List.mem_map_of_mem case_in)) ((h.whole type among).2.2.2.2.2 case case_in).2 long constants_long within constants_fit
  have shape {one : Int × Entry} (among : one ∈ written.added names ids frame.indices found taken.plain) : ∃ place type, written.types[place]? = some type ∧
      (one = (ids.getD (written.first place) 0, ⟨names, type.type, .postulate⟩, some (written.block names ids frame.indices found taken.plain)) ∨
      ∃ case ∈ (written.family names ids frame.indices found place type).cases, one = (case.id, ⟨names, case.type, .case (ids.getD (written.first place) 0) case.fields⟩, none)) := by
    obtain ⟨place, type, is, among⟩ := WrittenBlock.added_among.mp among
    refine ⟨place, type, is, ?_⟩
    rcases List.mem_cons.mp among with rfl | among
    · exact .inl rfl
    · obtain ⟨case, inside, rfl⟩ := List.mem_map.mp among; exact .inr ⟨case, inside, rfl⟩
  have case_type {place : Nat} {type : WrittenType} {case : Case} (among : case ∈ (written.family names ids frame.indices found place type).cases) : ∃ case' ∈ type.cases, case.type = written.given case' (written.constants names ids) := by
    obtain ⟨at_, is⟩ := List.getElem?_of_mem among
    obtain ⟨case', at_is, rfl⟩ := by simpa [WrittenBlock.family, List.getElem?_mapIdx] using is
    exact ⟨case', List.mem_of_getElem? at_is, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro one among kind
    obtain ⟨_, _, -, rfl | ⟨_, -, rfl⟩⟩ := shape among
    · exact ⟨_, rfl⟩
    · cases kind
  · intro one among
    obtain ⟨_, _, -, rfl | ⟨_, -, rfl⟩⟩ := shape among <;> rfl
  · intro one among
    obtain ⟨_, type, is, rfl | ⟨case, case_in, rfl⟩⟩ := shape among
    · obtain ⟨-, closed, ⟨_, _, typed, _⟩, fits, -⟩ := h.whole type (List.mem_of_getElem? is)
      exact ⟨(fits.bare closed).wider within typed.founded, typed.founded.wider within⟩
    · obtain ⟨case', case_in, same⟩ := case_type case_in
      show Fit larger [] 0 case.type ∧ case.type.Founded larger
      rw [same]; exact case_fits (List.mem_of_getElem? is) case_in
  · intro one among
    obtain ⟨place, type, is, rfl | ⟨case, case_in, rfl⟩⟩ := shape among
    · exact .inl rfl
    · refine .inr (.inl ⟨_, _, _, _, rfl, header_in is, fun single single_is => ?_⟩)
      obtain ⟨family, case', family_in, same, alone, rfl⟩ := Block.single_is single_is
      obtain ⟨other, other_is⟩ := List.getElem?_of_mem family_in
      obtain ⟨type', type_is, rfl⟩ := WrittenBlock.family_at other_is
      obtain rfl := WrittenBlock.first_apart enough apart type_is is same
      obtain rfl := Option.some.inj (type_is.symm.trans is)
      rw [alone] at case_in
      obtain rfl := List.mem_singleton.mp case_in
      exact ⟨rfl, rfl⟩
  · intro id declared block among
    obtain ⟨place, type, is, same | ⟨_, -, same⟩⟩ := shape among
    · cases same
      refine ⟨rfl, fun plain => ?_, ⟨_, List.mem_of_getElem? (i := place) (by simp [WrittenBlock.block, List.getElem?_mapIdx, is]; rfl), rfl⟩, fun family family_in case case_in => ?_⟩
      · obtain ⟨facts, found_is, indices_is, -⟩ := h.licensed.plain plain
        have only : ∀ (place : Nat) type, written.types[place]? = some type → place = 0 ∧ type.cases.length = 1 := fun place type is => by
          obtain ⟨-, cases, cases_is, long⟩ := h.found_at is
          rw [found_is] at cases_is
          have low := (List.getElem?_eq_some_iff.mp cases_is).1
          obtain rfl : place = 0 := by simpa using low
          cases cases_is; exact ⟨rfl, long.symm⟩
        obtain ⟨rfl, one⟩ := only _ _ is
        obtain ⟨case, case_is⟩ := List.length_eq_one_iff.mp one
        have alone : written.types = [type] := by
          refine List.ext_getElem? fun other => ?_
          rcases other with _ | other
          · exact is
          · rcases at_ : written.types[other + 1]? with _ | type'
            · rfl
            · exact absurd (only _ _ at_).1 (by omega)
        refine ⟨_, _, by simp only [WrittenBlock.block, alone]; rfl, by simp [WrittenBlock.family, indices_is], by simp only [WrittenBlock.family, case_is]; rfl⟩
      · obtain ⟨other, other_is⟩ := List.getElem?_of_mem family_in
        obtain ⟨type', type_is, rfl⟩ := WrittenBlock.family_at other_is
        exact ⟨_, WrittenBlock.added_among.mpr ⟨other, type', type_is, List.mem_cons_of_mem _ (List.mem_map_of_mem case_in)⟩, rfl⟩
    · cases same
rests_on Inducted.belongs
/-- The world with a checked block is as settled as the one before. -/
theorem Inducted.settled {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {taken : Taken} (h : Inducted world names written types nesting made plain frame found taken) (settled : world.Settled) (enough : ids.length = written.first written.types.length)
    (opens : world.Opens (written.added names ids frame.indices found taken.plain)) : (world.grown (written.added names ids frame.indices found taken.plain)).Settled := by
  refine settled.grown opens (h.belongs enough opens.within (opens.added fun one among kind => ?_))
  obtain ⟨_, _, -, among⟩ := WrittenBlock.added_among.mp among
  rcases List.mem_cons.mp among with rfl | among
  · exact ⟨_, rfl⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; cases kind
rests_on Inducted.settled
end Language.Kernel
