/- A recursor is of a type of a block, and has the cases, the fields and the indices the block has for that type; so the world with the recursors in it is as settled as before. -/
import licensed_block
import counted
import containers_apart
import rooted
import history
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world larger : World} {written : WrittenBlock} {names : List String} {ids : List Int} {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken} {m : Making}

/-- A recursor's facts are those of a type of a block. -/
def Recursor.Of (world : World) (facts : Recursor) : Prop := ∃ block family, world.block facts.of = some block ∧ family ∈ block.families ∧ family.id = facts.of ∧ (∀ other ∈ block.families, other.id = family.id → other = family) ∧
  facts.cases = family.cases.map (·.id) ∧ facts.fields = family.cases.map (·.fields) ∧ facts.indices = family.indices
/-- What such a recursor is of is what a larger world holds of it, where the blocks are the same. -/
theorem Recursor.Of.belongs {facts : Recursor} (h : facts.Of world) (whole : world.Whole) (owned : ∀ id block, world.block id = some block → ∃ declared, world.declared id = some declared) (within : world.Within larger) (kept : ∀ {id block}, world.block id = some block → larger.block id = some block)
    (rules : ∀ rule ∈ facts.rules, Fit larger [] 0 rule ∧ rule.Among larger []) : facts.Belongs larger := by
  obtain ⟨block, family, block_is, family_in, own, alone, cases_are, fields_are, indices_are⟩ := h
  have now {id : Int} {declared : Declared} (is : world.declared id = some declared) : ∃ later, larger.declared id = some later ∧ later.levels.length = declared.levels.length :=
    let ⟨_, there, _⟩ := within.declared (names := declared.levels) (type := declared.type) (kind := declared.kind) is; ⟨_, there, by rw [within.kept is there]⟩
  obtain ⟨owner, owner_is⟩ := owned _ _ block_is
  obtain ⟨owner', owner_now, owner_long⟩ := now owner_is
  refine ⟨⟨owner', owner_now, fun case among => ?_⟩, ⟨block, kept block_is⟩, rules, fun single single_is => ?_⟩
  · rw [cases_are] at among
    obtain ⟨case, case_in, rfl⟩ := List.mem_map.mp among
    obtain ⟨_, made, again, made_is, long⟩ := whole.families _ _ family case block_is family_in own case_in
    cases owner_is.symm.trans again
    obtain ⟨made', made_now, made_long⟩ := now made_is
    exact ⟨fun zero => by (rw [zero, whole.unnamed] at made_is; cases made_is), made', made_now, by omega⟩
  · obtain ⟨_, block_is', single_is⟩ := Option.bind_eq_some_iff.mp single_is
    cases (kept block_is).symm.trans block_is'
    unfold Block.single at single_is
    split at single_is
    · next id case found =>
      have same := alone _ (List.mem_of_find?_eq_some found) (by have := List.find?_some found; simp only [decide_eq_true_eq] at this; exact this.trans own.symm)
      cases single_is
      rw [cases_are, fields_are, indices_are, ← same]
      exact ⟨rfl, rfl, rfl⟩
    · cases single_is
rests_on Recursor.Of.belongs

/-- A variable that stands for a container is turned back into what the container begins with, or into a case of that. -/
theorem Making.Turns.of_container {hypotheses : Hypotheses} {key id : Int} {levels : List Level} {container : Container} {rest : List Term} {made : Term} (apart : (m.containers.map (·.1)).Nodup) (among : (key, container) ∈ m.containers)
    (leads : ∀ given : List Term, given.length = m.parameters.length → (container.is.given_all given).head = .constant id levels) (h : m.Turns world hypotheses ((Term.free key).applied (variables_of m.parameters ++ rest)) made) :
    match container.place with | none => made.head = .constant id levels | some place => (Term.constant id levels).case_of world place = some made.head := by
  obtain ⟨container', turned, among', count, leading, is, rfl⟩ := h.head_container (key := key) (by rw [Term.head_applied]; rfl) (List.mem_map_of_mem among)
  obtain rfl : container' = container := by
    obtain ⟨one, one_is⟩ := List.getElem?_of_mem among
    obtain ⟨other, other_is⟩ := List.getElem?_of_mem among'
    obtain ⟨low, one_is⟩ := List.getElem?_eq_some_iff.mp one_is
    obtain ⟨low', other_is⟩ := List.getElem?_eq_some_iff.mp other_is
    obtain rfl := (apart.getElem_inj (hi := by simpa using low) (hj := by simpa using low')).mp (by simp [one_is, other_is])
    rw [one_is] at other_is; cases other_is; rfl
  rw [Term.arguments_applied] at count
  have lead := leads (turned.take m.parameters.length) (by simp [count, Term.arguments, variables_of])
  rw [Term.head_applied]
  cases place : container'.place with
  | none => rw [place] at is; subst is; rw [lead]; rfl
  | some at_ =>
    rw [place] at is
    simp only [lead] at is
    simp only [is]
    simp only [Term.case_of, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at is
    obtain ⟨_, _, _, _, case, _, rfl⟩ := is
    rfl
rests_on Making.Turns.of_container

/-- A recursor made for a block is of a type of a block of the world: its own, or the one a container of it is of. -/
theorem Recursed.of_block {rnames : List String} {rids : List Int} {told : List (Term × Recursor)} (inducted : Inducted world names written types nesting made plain frame found taken) (counted : world.Counted) (enough : ids.length = written.first written.types.length)
    (added : world.Added (written.added names ids frame.indices found taken.plain) larger)
    (h : Recursed larger (written.block names ids frame.indices found taken.plain) (names.map .parameter) (nesting.closing written.parameters (made ++ plain)) (nesting.nested (written.constants names ids)) frame taken found rnames rids told)
    {place : Nat} {type : Term} {facts : Recursor} (is : told[place]? = some (type, facts)) : facts.Of larger := by
  obtain ⟨m, types', news, adds, made', hypotheses, ⟨news_long, adds_long, m_is, types1, types2, types3, types4, chain1, later1, chain3, -, -⟩, right, told_long, each⟩ := h
  obtain ⟨licenses, -⟩ := each place type facts is
  have params : m.parameters.length = written.parameters := let ⟨_, _, _, _, count⟩ := right.parameters; count
  have types_is : m.types = ((written.block names ids frame.indices found taken.plain).families.map fun family => Term.constant family.id (names.map .parameter)) ++ news.map .free := congrArg Making.types m_is
  have cases_is : m.cases = (written.block names ids frame.indices found taken.plain).families.map (·.standing (names.map .parameter)) ++ adds.map (·.cases.map .free) := congrArg Making.cases m_is
  have containers_is : m.containers = adds.flatMap (·.containers) := congrArg Making.containers m_is
  have low : place < (made ++ plain).length := by
    have := (List.getElem?_eq_some_iff.mp is).1; rw [told_long] at this; simpa [Nesting.closing, WrittenBlock.turned] using this
  have type_is := List.getElem?_eq_getElem low
  have closed_is : (nesting.closing written.parameters (made ++ plain)).types[place]? = some ((made ++ plain)[place].turned (Term.over false ((WrittenBlock.mk written.parameters (made ++ plain)).entered nesting.keys))) := by
    simp only [Nesting.closing, WrittenBlock.turned, List.getElem?_map, type_is, Option.map_some]
  have stood_is : ((nesting.closing written.parameters (made ++ plain)).stood m.types).types[place]? = some (((made ++ plain)[place].turned (Term.over false ((WrittenBlock.mk written.parameters (made ++ plain)).entered nesting.keys))).turned ((nesting.closing written.parameters (made ++ plain)).given · m.types)) := by
    rw [WrittenBlock.stood, WrittenBlock.turned, List.getElem?_map, closed_is]; rfl
  obtain ⟨-, founds, founds_is, founds_long, -⟩ := inducted.counts_plain type_is
  obtain ⟨minors, standing, minors_is, standing_is, fields, rules_long, -, cases_long, cases⟩ := licenses.cases
  obtain ⟨minors_long, asks⟩ := right.minors.2 place _ minors stood_is minors_is
  simp only [WrittenType.turned, List.length_map] at minors_long
  obtain ⟨indices, major, major_right, -, turned, levels', major_turns, major_head⟩ := licenses.type
  rw [major_right.is] at major_turns
  have fields_are (standing_long : standing.length = founds.length) : facts.fields = founds.map (·.fields) := by
    rw [fields]
    refine List.ext_getElem (by simp [minors_long, founds_long]) fun at_ low low' => ?_
    simp only [List.length_map] at low low'
    simp only [List.getElem_map]
    exact (asks at_ _ founds[at_] standing[at_] minors[at_] (List.getElem?_eq_getElem (by simpa [WrittenType.turned] using founds_long ▸ low')) (by rw [List.getD_eq_getElem?_getD, founds_is]; exact List.getElem?_eq_getElem low')
      (by rw [List.getD_eq_getElem?_getD, standing_is]; exact List.getElem?_eq_getElem (by simp only [Option.getD_some]; omega)) (List.getElem?_eq_getElem low)).long
  rcases Nat.lt_or_ge place written.types.length with first | last
  · -- a type of the block itself
    have written_is := List.getElem?_eq_getElem first
    have family_is : (written.block names ids frame.indices found taken.plain).families[place]? = some (written.family names ids frame.indices found place written.types[place]) := by simp [WrittenBlock.block, List.getElem?_mapIdx, written_is]
    have family_low := (List.getElem?_eq_some_iff.mp family_is).1
    have count := inducted.cases_long (ids := ids) (indices := frame.indices) (plain_ := taken.plain) place _ _ family_is closed_is
    simp only [WrittenType.turned, List.length_map] at count
    have of_is : facts.of = (written.family names ids frame.indices found place written.types[place]).id := by
      rw [Making.type, List.getD_eq_getElem?_getD, types_is, List.getElem?_append_left (by simpa using family_low), List.getElem?_map, family_is] at major_turns
      have := major_turns.head_constant (by rw [Term.head_applied]; rfl)
      rw [major_head] at this
      first | exact (Term.constant.inj this).1 | exact (Term.constant.inj this).1.symm
    have standing_are : standing = (written.family names ids frame.indices found place written.types[place]).standing (names.map .parameter) := by
      rw [cases_is, List.getElem?_append_left (by simpa using family_low), List.getElem?_map, family_is] at standing_is
      exact (Option.some.inj standing_is).symm
    have standing_long : standing.length = founds.length := by rw [standing_are, founds_long, ← count]; simp [Family.standing]
    have known := (added.here _ (WrittenBlock.added_among.mpr ⟨place, _, written_is, List.mem_cons_self⟩)).2
    have apart : ids.Nodup := by have := added.apart; rwa [WrittenBlock.added_ids enough] at this
    refine ⟨_, _, of_is ▸ known, List.mem_of_getElem? family_is, of_is.symm, fun other other_in same => ?_, ?_, ?_, ?_⟩
    · obtain ⟨at_, other_is⟩ := List.getElem?_of_mem other_in
      obtain ⟨type', type_is', rfl⟩ := WrittenBlock.family_at other_is
      obtain rfl := WrittenBlock.first_apart enough apart type_is' written_is same
      cases written_is.symm.trans type_is'; rfl
    · refine List.ext_getElem (by rw [cases_long, standing_are]; simp [Family.standing]) fun at_ low low' => ?_
      simp only [List.length_map] at low'
      have standing_at : standing[at_]? = some (.constant ((written.family names ids frame.indices found place written.types[place]).cases[at_]).id (names.map .parameter)) := by rw [standing_are]; simp [Family.standing, List.getElem?_eq_getElem low']
      obtain ⟨_, _, turns, head⟩ := cases at_ _ _ _ (List.getElem?_eq_getElem low) standing_at (List.getElem?_eq_getElem (show at_ < minors.length by omega))
      have := turns.head_constant (by rw [Term.head_applied]; rfl)
      rw [head] at this
      rw [List.getElem_map]; first | exact (Term.constant.inj this).1 | exact (Term.constant.inj this).1.symm
    · rw [fields_are standing_long]
      refine List.ext_getElem (by simp [founds_long, count]) fun at_ low low' => ?_
      simp only [List.length_map] at low
      simp [WrittenBlock.family, fieldsFound, founds_is, List.getElem?_eq_getElem low]
    · have := licenses.indices
      simp [WrittenBlock.family, List.getD_eq_getElem?_getD, this]
  · -- a type added for a container
    obtain ⟨_, unwound⟩ := inducted.unwound
    have made_long : made.length = written.types.length := by have := unwound.long; simpa [WrittenBlock.over, WrittenBlock.turned] using this
    have families_long : (written.block names ids frame.indices found taken.plain).families.length = written.types.length := by simp [WrittenBlock.block]
    have nested_long : (nesting.nested (written.constants names ids)).length = nesting.added.length := by simp [Nesting.nested]
    have count := unwound.stood.count
    rw [List.length_append] at low
    generalize at_is : place - written.types.length = at_
    have place_is : place = made.length + at_ := by omega
    have add_low : at_ < adds.length := by omega
    have add_is := List.getElem?_eq_getElem add_low
    generalize adds[at_] = add at add_is
    have one_is := List.getElem?_eq_getElem (show at_ < nesting.added.length by omega)
    generalize nesting.added[at_] = one at one_is
    obtain ⟨_, _, -, ⟨news_at, nested_at, type', type_is', case_count, -⟩, -⟩ := (chain3.each StoodIn.grows).2 at_ add add_is
    rw [List.getElem?_drop, families_long, show written.types.length + at_ = place by omega, stood_is] at type_is'
    cases type_is'
    simp only [WrittenType.turned, List.length_map] at case_count
    have add_term : add.is = (Term.over true nesting.parameters one.2).instead (nesting.keys.zip (written.constants names ids)) := by
      simp only [Nesting.nested, List.getElem?_map, one_is, Option.map_some, Option.some.injEq] at nested_at; exact nested_at.symm
    obtain ⟨id, levels, args, block, family, container_is, block_is, family_in, own, indices_at, founds', founds_is', fields'⟩ := inducted.container_counts counted one_is
    rw [← place_is] at indices_at founds_is'
    cases founds_is.symm.trans founds_is'
    have indices_are := Option.some.inj (licenses.indices.symm.trans indices_at)
    obtain ⟨alone, -, -⟩ := counted _ _ block_is family family_in own
    have apart : (m.containers.map (·.1)).Nodup := containers_is ▸ StandIn.apart (by omega) chain1 later1 chain3
    have leads (given : List Term) (long : given.length = m.parameters.length) : (add.is.given_all given).head = .constant id levels := by rw [add_term]; exact inducted.container_head container_is (long.trans params)
    have add_in := List.mem_of_getElem? add_is
    have block_there := added.block_kept block_is
    have standing_are : standing = add.cases.map .free := by
      rw [cases_is, List.getElem?_append_right (by simp only [List.length_map]; omega), List.length_map, families_long, at_is, List.getElem?_map, add_is] at standing_is
      exact (Option.some.inj standing_is).symm
    have standing_long : standing.length = founds.length := by rw [standing_are, founds_long, ← case_count]; simp
    have of_is : facts.of = id := by
      rw [Making.type, List.getD_eq_getElem?_getD, types_is, List.getElem?_append_right (by simp only [List.length_map]; omega), List.length_map, families_long, at_is, List.getElem?_map, news_at] at major_turns
      have := Making.Turns.of_container (container := ⟨add.is, none⟩) apart (containers_is ▸ List.mem_flatMap.mpr ⟨add, add_in, List.mem_cons_self⟩) leads major_turns
      simp only [major_head, Term.constant.injEq] at this; exact this.1
    have families_same : founds.length = family.cases.length := by simpa using congrArg List.length fields'
    refine ⟨block, family, of_is ▸ block_there, family_in, of_is ▸ own, alone, ?_, (fields_are standing_long).trans fields', indices_are⟩
    refine List.ext_getElem (by rw [cases_long, standing_long, families_same, List.length_map]) fun place' low low' => ?_
    simp only [List.length_map] at low'
    have case_low : place' < add.cases.length := by rw [standing_are, List.length_map] at standing_long; omega
    have standing_at : standing[place']? = some (.free add.cases[place']) := by rw [standing_are]; simp [List.getElem?_eq_getElem case_low]
    obtain ⟨_, _, turns, head⟩ := cases place' _ _ _ (List.getElem?_eq_getElem low) standing_at (List.getElem?_eq_getElem (show place' < minors.length by omega))
    have := Making.Turns.of_container (container := ⟨add.is, some place'⟩) apart (containers_is ▸ List.mem_flatMap.mpr ⟨add, add_in, List.mem_cons_of_mem _ (List.mem_iff_getElem?.mpr ⟨place', by simp [List.getElem?_mapIdx, List.getElem?_eq_getElem case_low]⟩)⟩) leads turns
    simp only [head, Term.case_of, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at this
    obtain ⟨_, block_is', family', family_is', case, case_is, same⟩ := this
    cases block_there.symm.trans block_is'
    obtain rfl := alone _ (List.mem_of_find?_eq_some family_is') (by have := List.find?_some family_is'; simp only [decide_eq_true_eq] at this; exact this.trans own.symm)
    rw [List.getElem?_eq_getElem low'] at case_is; cases case_is
    rw [List.getElem_map]; first | exact same | exact same.symm | exact (Term.constant.inj same).1 | exact (Term.constant.inj same).1.symm
rests_on Recursed.of_block

/-! ### The world with its recursors -/

/-- A term that names what is declared and these ids, at so many levels, fits where they are declared with as many. -/
theorem Term.Answers.fits {rids : List Int} {count : Nat} {term : Term} (h : term.Answers world rids count) (within : world.Within larger) (unnamed : larger.declared 0 = none) (there : ∀ id ∈ rids, ∃ declared, larger.declared id = some declared ∧ declared.levels.length = count) : Fit larger [] 0 term ∧ term.Among larger [] := by
  refine ⟨h.1.wherever fun part among declared is => ?_, fun part among => ?_⟩
  · rcases h.2 part among with zero | ⟨before, was⟩ | ⟨listed, same⟩
    · rw [zero, unnamed] at is; cases is
    · rw [h.1.part part among before was, within.kept was is]
    · obtain ⟨_, is', long⟩ := there _ listed
      cases is.symm.trans is'; rw [same, long]
  · rcases h.2 part among with zero | ⟨before, was⟩ | ⟨listed, -⟩
    · exact .inl zero
    · obtain ⟨_, now, _⟩ := within.declared (names := before.levels) (type := before.type) (kind := before.kind) was
      exact .inr (.inr ⟨_, now⟩)
    · obtain ⟨now, is, _⟩ := there _ listed; exact .inr (.inr ⟨now, is⟩)
/-- The types of a block among its facts: each the constant of it, at the block's own levels. -/
def BlockTypes (objects : List Object) (block : Block) (levels : List Level) (value : Value) : Prop := ∃ address fields constants, value = .object address ∧ objects[address]? = some (.record "InductiveFacts" fields) ∧ fields.lookup "types" = some constants ∧
  AllHeld objects (block.families.map fun family => .constant family.id levels) constants
/-- The world knows the block, whose facts these are, by each of its types, and each type as it was written. -/
def World.Holds (world : World) (names : List String) (written : WrittenBlock) (objects : List Object) (value : Value) : Prop :=
  ∃ ids indices found plain, Blocks objects (written.block names ids indices found plain) value ∧ BlockTypes objects (written.block names ids indices found plain) (names.map .parameter) value ∧ (∀ family ∈ (written.block names ids indices found plain).families, world.block family.id = some (written.block names ids indices found plain)) ∧
    ∀ (place : Nat) type, written.types[place]? = some type → ∃ kind, world.declared (ids.getD (written.first place) 0) = some ⟨names, type.type, kind⟩

/-- What a block's types and cases name comes back to no promise it keeps, where the lists have none of these. -/
theorem WrittenBlock.stands_apart {ids : List Int} {indices : List Nat} {found : List (List CaseFound)} {plain : Bool} {waits : Int → Prop} {all : Dependences} (enough : ids.length = written.first written.types.length)
    (clear_ : ∃ rests, Rooted world waits rests all ∧ rests.Clear written.terms ids) (vacant : world.Vacant waits (written.added names ids indices found plain)) (new : ∀ one ∈ written.added names ids indices found plain, one.2.2 = none → world.declared one.1 = none) :
    all.Apart world written.Rests (written.added names ids indices found plain) := by
  obtain ⟨rests, rooted, clear_⟩ := clear_
  intro one among told rest
  refine ⟨fun used names' other among' known reaches => clear_ used ((rest used).mp names') other.1 ?_ ((rooted.exact_.finds _ _).mpr ⟨reaches, (rooted.waits _ ?_).1⟩), fun known used uses => (rest used).mpr ?_⟩
  · rw [← WrittenBlock.added_is enough] at among'; exact (List.of_mem_zip among').1
  · obtain ⟨place, is⟩ := List.getElem?_of_mem among'
    exact ((vacant place other is).resolve_left (World.grown_declared known)).1
  · obtain ⟨place, type, type_is, inside⟩ := WrittenBlock.added_among.mp among
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨type.type, List.mem_flatMap.mpr ⟨type, List.mem_of_getElem? type_is, List.mem_cons_self⟩, uses⟩
    · refine absurd (new one among ?_) known
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; rfl
rests_on WrittenBlock.stands_apart
/-- The world with a block and its recursors is as settled as before, its counts hold, and what each of its declarations rests on is exact again. -/
theorem BlockLetIn.settled {r : Roll} {waits : Int → Prop} {dependences : Dependences} {value : Value} {state after : State} (settled : world.Settled) (counted : world.Counted) (h : BlockLetIn world (r.rooted world waits dependences) names written value state after) : ∃ added larger more, world.Within larger ∧ larger.Settled ∧ larger.Counted ∧ larger.Holds names written (r.seen after.objects) value ∧ (larger.counting = world.counting ∧ larger.signs = world.signs) ∧ world.Vacant waits added ∧ dependences.Blocked world names written added larger more ∧ Goes larger (r.rooted larger (Unkept waits added) more) state after := by
  obtain ⟨ids, rids, types, nesting, made, plain, frame, found, taken, told, enough, inducted, opens, settled', recursed, long, opens', ⟨f, rfl, facts_⟩, clear_, vacant, cased, vacant', rid_new, goes⟩ := h
  have apart_ := WrittenBlock.stands_apart enough clear_ vacant cased
  obtain ⟨between, more, joined, joined', goes⟩ := goes.rooted_twice opens vacant apart_ opens' (vacant'.fresh fun one among => rid_new _ (List.of_mem_zip among).1)
  have blocked : dependences.Blocked world names written _ _ more := ⟨_, between, apart_, rfl, ⟨ids, rids, types, nesting, made, plain, frame, found, taken, told, enough, inducted, rfl, opens, settled', recursed, long, rfl, opens', cased, rid_new⟩, joined, joined'⟩
  clear joined joined'
  have types_ : BlockTypes (r.seen after.objects) (written.block names ids frame.indices found taken.plain) (names.map .parameter) (.object f) :=
    let ⟨_, _, _, _, _, _, _, _, _, _, there, _, is, _, _, _, _, _, _, _, _, _, all, _⟩ := facts_.reads; ⟨f, _, _, rfl, there, is, all⟩
  have added := opens.added WrittenBlock.firm
  have earlier := opens.within
  have known : ∀ family ∈ (written.block names ids frame.indices found taken.plain).families, (world.grown (written.added names ids frame.indices found taken.plain)).block family.id = some (written.block names ids frame.indices found taken.plain) := fun family among => by
    obtain ⟨place, is⟩ := List.getElem?_of_mem among
    simp only [WrittenBlock.block, List.getElem?_mapIdx, Option.map_eq_some_iff] at is
    obtain ⟨type, type_is, rfl⟩ := is
    exact (added.here (ids.getD (written.first place) 0, ⟨names, type.type, .postulate⟩, some (written.block names ids frame.indices found taken.plain)) (WrittenBlock.added_among.mpr ⟨place, type, type_is, List.mem_cons_self⟩)).2
  have headed (place : Nat) (type : WrittenType) (is : written.types[place]? = some type) := (added.here (ids.getD (written.first place) 0, ⟨names, type.type, .postulate⟩, some (written.block names ids frame.indices found taken.plain)) (WrittenBlock.added_among.mpr ⟨place, type, is, List.mem_cons_self⟩)).1
  have same : (world.grown (written.added names ids frame.indices found taken.plain)).counting = world.counting ∧ (world.grown (written.added names ids frame.indices found taken.plain)).signs = world.signs := ⟨added.counting, added.signs⟩
  have counted' := inducted.counted counted enough opens.within added
  generalize recursor_levels taken.anywhere names = rnames at *
  have of_ (place : Nat) (type : Term) (facts : Recursor) (is : told[place]? = some (type, facts)) : facts.Of (world.grown (written.added names ids frame.indices found taken.plain)) := recursed.of_block inducted counted enough added is
  generalize world.grown (written.added names ids frame.indices found taken.plain) = middle at *
  have entry {one : Int × Entry} (among : one ∈ rids.zip (told.map (Recursor.entry rnames))) : ∃ (place : Nat) (type : Term) (facts : Recursor), told[place]? = some (type, facts) ∧ one.1 ∈ rids ∧ one.2 = Recursor.entry rnames (type, facts) := by
    obtain ⟨place, is⟩ := List.getElem?_of_mem among
    obtain ⟨id_is, entry_is⟩ := List.getElem?_zip_eq_some.mp is
    obtain ⟨⟨type, facts⟩, told_is, same⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans entry_is)
    exact ⟨place, type, facts, told_is, List.mem_of_getElem? id_is, same.symm⟩
  have firm : ∀ one ∈ rids.zip (told.map (Recursor.entry rnames)), one.2.Firm := fun one among kind => by
    obtain ⟨_, _, _, -, -, is⟩ := entry among; rw [is] at kind; cases kind
  have added' := opens'.added firm
  have within' := opens'.within
  have blockless : ∀ id declared block, (id, declared, some block) ∉ rids.zip (told.map (Recursor.entry rnames)) := fun id declared block among => by
    obtain ⟨_, _, _, -, -, is⟩ := entry among; simp [Recursor.entry] at is
  have there : ∀ id ∈ rids, ∃ declared, (middle.grown (rids.zip (told.map (Recursor.entry rnames)))).declared id = some declared ∧ declared.levels.length = rnames.length := fun id listed => by
    obtain ⟨place, is⟩ := List.getElem?_of_mem listed
    have low : place < told.length := by have := (List.getElem?_eq_some_iff.mp is).1; omega
    have among : (id, Recursor.entry rnames told[place]) ∈ rids.zip (told.map (Recursor.entry rnames)) := List.mem_of_getElem? (i := place) (List.getElem?_zip_eq_some.mpr ⟨is, by simp [List.getElem?_eq_getElem low]⟩)
    exact ⟨_, (added'.here _ among).1, rfl⟩
  obtain ⟨_, _, _, _, _, _, -, -, -, each⟩ := recursed
  have unnamed : (middle.grown (rids.zip (told.map (Recursor.entry rnames)))).declared 0 = none := by rw [(added'.still 0 fun one among => added'.nonzero one among).1]; exact settled'.whole.unnamed
  have belongs : Belongs rnames (rids.zip (told.map (Recursor.entry rnames))) (middle.grown (rids.zip (told.map (Recursor.entry rnames)))) := by
    refine ⟨firm, fun one among => ?_, fun one among => ?_, fun one among => ?_, fun id declared block among => absurd among (blockless _ _ _)⟩
    · obtain ⟨_, _, _, -, -, is⟩ := entry among; rw [is]; rfl
    · obtain ⟨place, type, facts, told_is, -, is⟩ := entry among
      obtain ⟨-, -, ⟨types', _, _, typed, _⟩, fit, -⟩ := each place type facts told_is
      rw [is]
      have founded := typed.founded
      exact ⟨fit.wider within' founded, founded.wider within'⟩
    · obtain ⟨place, type, facts, told_is, -, is⟩ := entry among
      obtain ⟨-, -, -, -, answers⟩ := each place type facts told_is
      rw [is]
      refine .inr (.inr ⟨facts, rfl, ?_⟩)
      exact (of_ place type facts told_is).belongs settled'.whole (counted'.blocks settled') within' (added'.block_kept ·) fun rule inside => (answers rule inside).fits within' unnamed there
  exact ⟨_, _, more, earlier.then within', settled'.grown opens' belongs, counted'.grown within' added' fun id declared block among => absurd among (blockless _ _ _), ⟨ids, _, _, _, facts_.blocks, types_, fun family among => within'.block (known family among), fun place type is => let ⟨now, there, _⟩ := within'.declared (headed place type is); ⟨now, there⟩⟩, ⟨added'.counting.trans same.1, added'.signs.trans same.2⟩, vacant, blocked, goes⟩
rests_on BlockLetIn.settled
end Language.Kernel
