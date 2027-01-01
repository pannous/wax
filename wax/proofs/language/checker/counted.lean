/- The counts of a block hold of the types it was declared with: each header has just its parameters and indices, each case just those and its fields, whatever is given for the parameters. It is so in every settled world, and stays so with a block let in. -/
import belonging
import spans_kept
import grown
import licensed_plain
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world larger : World} {written : WrittenBlock} {names : List String} {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken} {ids : List Int}

/-- The type begins with just these parameters and these binders after them, and ends in none of the parameters. -/
def Term.Counts (parameters more : Nat) (type : Term) : Prop := type.spans = parameters + more ∧ type.Fixed parameters
/-- What is declared of a type of the block has as many levels as it; that and what is declared of its cases have the counts the block has, and a case's type is the block's own; no other of its types has its id. -/
def World.Counts (world : World) (block : Block) (family : Family) : Prop :=
  (∀ other ∈ block.families, other.id = family.id → other = family) ∧ (∃ declared, world.declared family.id = some declared ∧ declared.levels.length = block.levels.length ∧ declared.type.Counts block.parameters family.indices) ∧ ∀ case ∈ family.cases, ∃ made, world.declared case.id = some made ∧ made.type = case.type ∧ made.type.Counts block.parameters case.fields
/-- So it is for every block. -/
def World.Counted (world : World) : Prop := ∀ id block, world.block id = some block → ∀ family ∈ block.families, family.id = id → world.Counts block family
theorem World.Counts.wider {block : Block} {family : Family} (within : world.Within larger) (h : world.Counts block family) : larger.Counts block family := by
  obtain ⟨alone, ⟨declared, is, long, counts⟩, each⟩ := h
  obtain ⟨_, now, _⟩ := within.declared (names := declared.levels) (type := declared.type) (kind := declared.kind) is
  refine ⟨alone, ⟨_, now, long, counts⟩, fun case among => ?_⟩
  obtain ⟨made, is, counts⟩ := each case among
  obtain ⟨_, now, _⟩ := within.declared (names := made.levels) (type := made.type) (kind := made.kind) is
  exact ⟨_, now, counts⟩
theorem World.Counted.with (h : world.Counted) {id : Int} {declared : Declared} (free : world.Free id declared) : (world.with id declared).Counted := fun other block is family among own =>
  (h other block is family among own).wider (World.with_within free)
/-- With more declared, where each block among it has its counts. -/
theorem World.Counted.grown (h : world.Counted) {added : List (Int × Entry)} (within : world.Within larger) (is : world.Added added larger) (blocks : ∀ id declared block, (id, declared, some block) ∈ added → ∀ family ∈ block.families, larger.Counts block family) : larger.Counted :=
  fun id block known family among own => (is.block known).elim (fun ⟨declared, there⟩ => blocks id declared block there family among) fun before => (h id block before family among own).wider within

/-- Where a block is, its type is declared. -/
theorem World.Counted.blocks (h : world.Counted) (settled : world.Settled) (id : Int) (block : Block) (is : world.block id = some block) : ∃ declared, world.declared id = some declared := by
  obtain ⟨family, among, own⟩ := settled.owned id block is
  obtain ⟨-, ⟨declared, known, -⟩, -⟩ := h id block is family among own
  exact ⟨declared, own ▸ known⟩

/-! ### A block let in -/

theorem Nesting.Stood.leads {block : WrittenBlock} {done : Nat} (h : nesting.Stood world types block plain done) : nesting.Leads := fun one among => let ⟨_, id, levels, args, _, is, _⟩ := h.contains one among; ⟨id, levels, args, is⟩
/-- Each type of the block made plain has its counts, and so has each of its cases. -/
theorem Inducted.counts_plain (h : Inducted world names written types nesting made plain frame found taken) {place : Nat} {type : WrittenType} (is : (made ++ plain)[place]? = some type) :
    (∃ indices, frame.indices[place]? = some indices ∧ type.type.Counts written.parameters indices) ∧ ∃ cases, found[place]? = some cases ∧ cases.length = type.cases.length ∧
      ∀ (at_ : Nat) case facts, type.cases[at_]? = some case → cases[at_]? = some facts → case.Counts written.parameters facts.fields ∧ case.Low := by
  obtain ⟨_, unwound⟩ := h.unwound
  obtain ⟨_, entered, _, _, -, -, -, -, -, parameters, long, -, each⟩ := h.licensed.right
  have count : frame.parameters.length = written.parameters := by rw [parameters, List.length_map, long]; rfl
  have there : (nesting.closing written.parameters (made ++ plain)).types[place]? = some (type.turned (Term.over false ((WrittenBlock.mk written.parameters (made ++ plain)).entered nesting.keys))) := by
    simp only [Nesting.closing, WrittenBlock.turned, List.getElem?_map, is, Option.map_some]
  obtain ⟨⟨indices, indices_is, header⟩, cases, cases_is, same, all⟩ := each place _ there
  refine ⟨⟨indices, indices_is, count ▸ header.counts⟩, cases, cases_is, by simpa [WrittenType.turned] using same, fun at_ case facts case_is facts_is => ?_⟩
  have right := (all at_ _ facts (by simp only [WrittenType.turned, List.getElem?_map, case_is, Option.map_some]; rfl) facts_is)
  have keys_long : nesting.keys.length = (made ++ plain).length := unwound.keys_long
  have keys_are := WrittenBlock.entered_keys (block := ⟨written.parameters, made ++ plain⟩) (keys := nesting.keys) keys_long
  have whole : case.loose = 0 := by
    have among := List.mem_of_getElem? case_is
    rcases List.mem_append.mp (List.mem_of_getElem? is) with in_ | in_
    · exact ((unwound.fits type in_).2 case among).fit.closed
    · exact ((unwound.stood.fits type in_).2 case among).fit.closed
  have given := WrittenBlock.given_over (block := nesting.closing written.parameters (made ++ plain)) (entered := (WrittenBlock.mk written.parameters (made ++ plain)).entered nesting.keys) (case := case)
    (by simp only [Nesting.closing, WrittenBlock.turned, List.length_map]; rw [← keys_long, ← congrArg List.length keys_are, List.length_map]) whole
  have variables_ : frame.types.map Term.free = ((WrittenBlock.mk written.parameters (made ++ plain)).entered nesting.keys).map fun one => .free one.1 := by
    rw [h.framed.1]; conv => lhs; rw [← keys_are]
    simp [List.map_map, Function.comp_def]
  rw [variables_, given] at right
  exact ⟨count ▸ right.counts, right.low⟩
/-- Each type of the block, and each of its cases, has its counts as it is declared. -/
theorem Inducted.counts (h : Inducted world names written types nesting made plain frame found taken) {place : Nat} {type : WrittenType} (is : written.types[place]? = some type) :
    type.type.Counts written.parameters (frame.indices.getD place 0) ∧ ∀ (at_ : Nat) case, type.cases[at_]? = some case → (written.given case (written.constants names ids)).Counts written.parameters (fieldsFound found place at_) ∧ (written.given case (written.constants names ids)).Low := by
  obtain ⟨_, unwound⟩ := h.unwound
  obtain ⟨_, entered, _, _, -, -, -, -, apart, parameters, long, -, -⟩ := h.licensed.right
  have params : nesting.parameters.length = written.parameters := by
    have := congrArg List.length (h.framed.2.symm.trans parameters); simp only [List.length_map] at this; rw [this, long]; rfl
  have nodup : (nesting.parameters.map (·.1)).Nodup := by rw [← h.framed.2, parameters]; exact (List.nodup_append.mp apart).2.1
  have over_is : (written.over nesting.types).types[place]? = some (type.turned (written.given · (nesting.types.map .free))) := by simp only [WrittenBlock.over, WrittenBlock.turned, List.getElem?_map, is, Option.map_some]
  have low : place < made.length := by rw [unwound.long]; exact (List.getElem?_eq_some_iff.mp over_is).1
  have made_is := List.getElem?_eq_getElem low
  obtain ⟨header, long', restated⟩ := unwound.restated place _ _ over_is made_is
  obtain ⟨⟨indices, indices_is, counts⟩, cases, cases_is, same, all⟩ := h.counts_plain (by rw [List.getElem?_append_left low]; exact made_is)
  refine ⟨by rw [List.getD_eq_getElem?_getD, indices_is, Option.getD_some, ← show made[place].type = type.type from header]; exact counts, fun at_ case case_is => ?_⟩
  have over_case : (type.turned (written.given · (nesting.types.map .free))).cases[at_]? = some (written.given case (nesting.types.map .free)) := by simp only [WrittenType.turned, List.getElem?_map, case_is, Option.map_some]
  have low' : at_ < made[place].cases.length := by rw [long']; exact (List.getElem?_eq_some_iff.mp over_case).1
  have facts_is := List.getElem?_eq_getElem (show at_ < cases.length by omega)
  have again := restated at_ _ _ over_case (List.getElem?_eq_getElem low')
  obtain ⟨counts, low_⟩ := all at_ _ _ (List.getElem?_eq_getElem low') facts_is
  have right := again.counts unwound.stood.leads nodup (by rw [params]; exact counts)
  rw [params] at right
  have fields_are : fieldsFound found place at_ = cases[at_].fields := by simp only [fieldsFound, cases_is, Option.bind_some, facts_is, Option.map_some, Option.getD_some]
  rw [fields_are]
  refine ⟨counts_given (one := nesting.types.map .free) (fun value among => ?_) (fun value among => ?_) right, low_given (one := nesting.types.map .free) (fun value among level is => ?_) (again.low unwound.stood.leads low_)⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; trivial
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; cases is
/-- No case of a block is declared as a universe. -/
theorem Inducted.cases_low (h : Inducted world names written types nesting made plain frame found taken) : ∀ one ∈ written.added names ids frame.indices found taken.plain, one.2.2 = none → one.2.1.type.Low := by
  intro one among case
  obtain ⟨place, type, type_is, among⟩ := WrittenBlock.added_among.mp among
  rcases List.mem_cons.mp among with rfl | among
  · cases case
  obtain ⟨case_, case_in, rfl⟩ := List.mem_map.mp among
  obtain ⟨at_, is⟩ := List.getElem?_of_mem case_in
  obtain ⟨case', at_is, rfl⟩ := by simpa [WrittenBlock.family, List.getElem?_mapIdx] using is
  exact ((h.counts (ids := ids) type_is).2 at_ case' at_is).2
rests_on Inducted.cases_low
/-- With a block let in the counts hold of it too. -/
theorem Inducted.counted (h : Inducted world names written types nesting made plain frame found taken) (counted : world.Counted) (enough : ids.length = written.first written.types.length) (within : world.Within larger) (added : world.Added (written.added names ids frame.indices found taken.plain) larger) : larger.Counted := by
  refine counted.grown within added fun id declared block among family family_in => ?_
  obtain ⟨_, _, -, among⟩ := WrittenBlock.added_among.mp among
  obtain rfl : block = written.block names ids frame.indices found taken.plain := by
    rcases List.mem_cons.mp among with same | among
    · cases same; rfl
    · obtain ⟨_, _, same⟩ := List.mem_map.mp among; cases same
  obtain ⟨place, family_is⟩ := List.getElem?_of_mem family_in
  obtain ⟨type, type_is, rfl⟩ := WrittenBlock.family_at family_is
  obtain ⟨header, cases⟩ := h.counts (ids := ids) type_is
  refine ⟨fun other other_in same => ?_, ⟨_, (added.here _ (WrittenBlock.added_among.mpr ⟨place, type, type_is, List.mem_cons_self⟩)).1, by rfl, header⟩, fun case case_in => ?_⟩
  · obtain ⟨at_, other_is⟩ := List.getElem?_of_mem other_in
    obtain ⟨type', type_is', rfl⟩ := WrittenBlock.family_at other_is
    have apart : ids.Nodup := by have := added.apart; rwa [WrittenBlock.added_ids enough] at this
    obtain rfl := WrittenBlock.first_apart enough apart type_is' type_is same
    cases type_is.symm.trans type_is'; rfl
  have declared_ := (added.here _ (WrittenBlock.added_among.mpr ⟨place, type, type_is, List.mem_cons_of_mem _ (List.mem_map_of_mem case_in)⟩)).1
  refine ⟨_, declared_, ?_⟩
  obtain ⟨at_, is⟩ := List.getElem?_of_mem case_in
  obtain ⟨case', at_is, rfl⟩ := by simpa [WrittenBlock.family, List.getElem?_mapIdx] using is
  exact ⟨by rfl, (cases at_ case' at_is).1⟩
rests_on Inducted.counted

/-! ### A container's own block -/

/-- A type added for a container has the indices of the container's, and its cases the fields of the container's cases. -/
theorem Inducted.container_counts (h : Inducted world names written types nesting made plain frame found taken) (counted : world.Counted) {place : Nat} {one : Int × Term} (is : nesting.added[place]? = some one) :
    ∃ id levels args block family, one.2 = (Term.constant id levels).applied args ∧ world.block id = some block ∧ family ∈ block.families ∧ family.id = id ∧ frame.indices[made.length + place]? = some family.indices ∧
      ∃ cases, found[made.length + place]? = some cases ∧ cases.map (·.fields) = family.cases.map (·.fields) := by
  obtain ⟨_, unwound⟩ := h.unwound
  have stood := unwound.stood
  obtain ⟨_, entered, _, _, -, -, -, -, apart, parameters, long, -, -⟩ := h.licensed.right
  have params : nesting.parameters.length = written.parameters := by
    have := congrArg List.length (h.framed.2.symm.trans parameters); simp only [List.length_map] at this; rw [this, long]; rfl
  have nodup : (nesting.parameters.map (·.1)).Nodup := by rw [← h.framed.2, parameters]; exact (List.nodup_append.mp apart).2.1
  have low : place < plain.length := by rw [stood.count]; exact (List.getElem?_eq_some_iff.mp is).1
  have type_is := List.getElem?_eq_getElem low
  obtain ⟨id, levels, args, block, one_is, block_is, args_long, -⟩ := (stood.contains one (List.mem_of_getElem? is)).2
  obtain ⟨-, id', levels', args', block', family, declared, one_is', block_is', family_in, own, declares, header, cases_long, each⟩ := stood.copies place one _ is type_is
  have same := one_is.symm.trans one_is'
  have heads := congrArg Term.head same
  have arguments := congrArg Term.arguments same
  simp only [Term.head_applied, Term.head, Term.constant.injEq] at heads
  simp only [Term.arguments_applied, Term.arguments, List.nil_append] at arguments
  obtain ⟨rfl, rfl⟩ := heads
  subst arguments
  cases block_is.symm.trans block_is'
  obtain ⟨-, ⟨_, declares', -, counts⟩, each_case⟩ := counted _ _ block_is family family_in own
  rw [own, declares] at declares'; cases declares'
  have left {declared : Declared} {more : Nat} (counts : declared.type.Counts block.parameters more) : (nesting.at levels args declared).spans = written.parameters + more := by
    obtain ⟨long, fixed⟩ := counts
    rw [← args_long] at long fixed
    rw [Nesting.at, spans_over, params, Term.Fixed.left (fixed_levels.mpr fixed) (by rw [spans_levels]; omega), spans_levels]
    omega
  obtain ⟨⟨indices, indices_is, long_header, -⟩, cases, cases_is, same_long, all⟩ := h.counts_plain (place := made.length + place) (type := plain[place]) (by rw [List.getElem?_append_right (by omega)]; simpa using type_is)
  refine ⟨id, levels, args, block, family, one_is, block_is, family_in, own, ?_, cases, cases_is, ?_⟩
  · rw [header, left counts] at long_header
    rw [indices_is]; congr 1; omega
  refine List.ext_getElem (by simp [same_long, cases_long]) fun at_ low low' => ?_
  simp only [List.length_map] at low low'
  simp only [List.getElem_map]
  have low'' : at_ < plain[place].cases.length := by omega
  obtain ⟨made', made_is, restated, -⟩ := each at_ _ _ (List.getElem?_eq_getElem low') (List.getElem?_eq_getElem low'')
  obtain ⟨_, made_is', -, counts⟩ := each_case _ (List.getElem_mem low')
  rw [made_is] at made_is'; cases made_is'
  have written_counts := (all at_ _ _ (List.getElem?_eq_getElem low'') (List.getElem?_eq_getElem low)).1
  have := (restated.counts stood.leads nodup (by rw [params]; exact written_counts)).1
  rw [left counts, params] at this
  omega
rests_on Inducted.container_counts
end Language.Kernel
