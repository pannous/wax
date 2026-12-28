/- `block_declarations`: the block checked, its facts written, and every type and case of it declared. -/
import declared_parts
import inducting
import licensing
import written_terms
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {written : WrittenBlock} {names : List String} {ids : List Int} {w i e levels : Value} {own : Nat → Bool}

/-! ### The whole block -/

/-- Each type of the block has its cases among what the checks found, at its own place. -/
theorem Inducted.found_at {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {taken : Taken} (h : Inducted world names written types nesting made plain frame found taken) {place : Nat} (is : written.types[place]? = some type) :
    (∃ count, frame.indices[place]? = some count) ∧ ∃ cases, found[place]? = some cases ∧ cases.length = type.cases.length := by
  obtain ⟨before, unwound⟩ := h.unwound
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, each⟩ := h.licensed.right
  have low : place < made.length := by rw [unwound.long]; simpa [WrittenBlock.over, WrittenBlock.turned] using (List.getElem?_eq_some_iff.mp is).1
  have made_is := List.getElem?_eq_getElem low
  have over_is : (written.over nesting.types).types[place]? = some (type.turned (written.given · (nesting.types.map .free))) := by simp [WrittenBlock.over, WrittenBlock.turned, is]
  have restated := (unwound.restated place _ _ over_is made_is).2.1
  obtain ⟨⟨count, count_is, -⟩, cases, cases_is, long, -⟩ := each place (made[place].turned (Term.over false ((WrittenBlock.mk written.parameters (made ++ plain)).entered nesting.keys))) (by
    show ((made ++ plain).map _)[place]? = _
    rw [List.getElem?_map, List.getElem?_append_left low, made_is]; rfl)
  exact ⟨⟨count, count_is⟩, cases, cases_is, by simpa [WrittenType.turned, restated] using long⟩
/-- The record of a block's facts with the ids of its cases written in it. -/
theorem Inducts.ided {objects : List Object} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {taken : Taken} {old : Value} {facts : Nat} (h : Inducts objects levels k written constants nesting made plain frame found taken old (.object facts)) :
    ∃ fields, objects[facts]? = some (.record "InductiveFacts" fields) ∧ ∀ objects' ids', Sees (hide (· == facts) objects) (hide (· == facts) objects') → objects'[facts]? = some (.record "InductiveFacts" (replaced "cases" ids' fields)) →
      Inducts objects' levels k written constants nesting made plain frame found taken ids' (.object facts) := by
  obtain ⟨_, fields, a, c, d, i, g, h, ⟨⟩, there, said, _, rfl, w1, l1, w2, l2, n, ix, f, rc⟩ := h
  refine ⟨_, there, fun objects' ids' sees there' => ⟨facts, _, a, c, d, i, g, h, rfl, there', by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at said ⊢
    simp [lookup_replaced, said], _, rfl, w1.seen sees, l1.seen sees, w2.seen sees, l2.seen sees, n.seen sees, let ⟨x, is, at_⟩ := ix; ⟨x, is, sees at_ (by nofun)⟩,
    f.seen sees fun _ _ h => h.seen sees, rc.seen sees fun _ _ h => h.seen sees fun _ _ h => h.seen sees⟩⟩
theorem Inducts.again {objects objects' : List Object} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {taken : Taken} {ids' : Value} {facts : Nat} (h : Inducts objects levels k written constants nesting made plain frame found taken ids' (.object facts))
    (sees : Sees (hide (· == facts) objects) (hide (· == facts) objects')) (same : ∀ object, objects[facts]? = some object → objects'[facts]? = some object) : Inducts objects' levels k written constants nesting made plain frame found taken ids' (.object facts) := by
  obtain ⟨_, fields, a, c, d, i, g, h, ⟨⟩, there, said, _, rfl, w1, l1, w2, l2, n, ix, f, rc⟩ := h
  exact ⟨facts, fields, a, c, d, i, g, h, rfl, same _ there, said, _, rfl, w1.seen sees, l1.seen sees, w2.seen sees, l2.seen sees, n.seen sees, let ⟨x, is, at_⟩ := ix; ⟨x, is, sees at_ (by nofun)⟩,
    f.seen sees fun _ _ h => h.seen sees, rc.seen sees fun _ _ h => h.seen sees fun _ _ h => h.seen sees⟩
theorem WrittenBlock.family_at {indices : List Nat} {plain : Bool} {place : Nat} {family : Family} (is : (written.block names ids indices found plain).families[place]? = some family) : ∃ type, written.types[place]? = some type ∧ family = written.family names ids indices found place type := by
  obtain ⟨type, type_is, rfl⟩ := by simpa [WrittenBlock.block, List.getElem?_mapIdx] using is
  exact ⟨type, type_is, rfl⟩
/-- The ids of a type's cases, as a list. -/
def WrittenBlock.case_ids (written : WrittenBlock) (ids : List Int) (place : Nat) (objects : List Object) (value : Value) : Prop := ∀ type, written.types[place]? = some type → Items objects ((List.range type.cases.length).map fun at_ => .int (ids.getD (written.first place + (1 + at_)) 0)) value
/-- What the logic's block says is what the record says. -/
theorem Inducts.blocks {objects : List Object} {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {taken : Taken} {cases_ value : Value} (h : Inducts objects levels k written (written.constants names ids) nesting made plain frame found taken cases_ value)
    (right : Inducted world names written types nesting made plain frame found taken) (named : Items objects (names.map .text) levels) (constants_ : AllHeld objects (written.constants names ids) k)
    (ided : NewList written.types.length (written.case_ids ids) objects cases_) :
    Blocks objects (written.block names ids frame.indices found taken.plain) value := by
  obtain ⟨facts, record, a, c, d, i, g, h, rfl, there, said, _, rfl, w1, l1, -, -, -, ix, f, -⟩ := h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at said
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ := said
  obtain ⟨address, T, items, rfl, block_there, listed, long, each⟩ := (w1.seen hide_sees).levelled (l1.seen hide_sees)
  obtain ⟨o, results, rfl, ids_there, ids_long, ids_each⟩ := ided
  have families_long {plain : Bool} : (written.block names ids frame.indices found plain).families.length = written.types.length := by simp [WrittenBlock.block]
  refine ⟨facts, record, address, levels, .object T, k, i, g, .object o, rfl, there, s1, block_there, named, ⟨T, items, rfl, listed, by simpa [families_long, WrittenBlock.turned] using long, ?_⟩, s2, ?_, s6, ?_, s7, ?_, s12, ⟨o, results, rfl, ids_there, ids_long.trans families_long.symm, ?_⟩, s10⟩
  · intro place family is
    obtain ⟨type, type_is, rfl⟩ := WrittenBlock.family_at is
    obtain ⟨item, item_is, t, name, x, c, rfl, type_there, held, cases_⟩ := each place (type.turned (written.given · (written.constants names ids))) (by simp [WrittenBlock.turned, type_is])
    refine ⟨_, item_is, t, name, x, c, rfl, type_there, ⟨_, held⟩, ?_⟩
    obtain ⟨l, items, rfl, cases_there, count, each⟩ := cases_
    refine ⟨l, items, rfl, cases_there, by simpa [WrittenBlock.family, WrittenType.turned] using count, fun place case is => ?_⟩
    obtain ⟨written_, case_is, rfl⟩ := by simpa [WrittenBlock.family, List.getElem?_mapIdx] using is
    exact each place (written.given written_ (written.constants names ids)) (by simp [WrittenType.turned, case_is])
  · obtain ⟨l, items, rfl, there, long, each⟩ := constants_
    refine ⟨l, items, rfl, there, by rw [long, families_long]; simp [WrittenBlock.constants], fun place family is => ?_⟩
    obtain ⟨type, type_is, rfl⟩ := WrittenBlock.family_at is
    obtain ⟨item, item_is, held⟩ := each place (written.constant names ids place) (by simp [WrittenBlock.constants, List.getElem?_range (List.getElem?_eq_some_iff.mp type_is).1])
    exact ⟨item, item_is, Named.is.mpr ⟨_, held⟩⟩
  · obtain ⟨l, rfl, indices_there⟩ := ix
    refine ⟨l, _, rfl, hide_sees indices_there (by nofun), ?_, fun place family is => ?_⟩
    · rw [families_long, List.length_map]
      refine Nat.le_of_not_lt fun less => ?_
      obtain ⟨⟨count, is⟩, -⟩ := right.found_at (List.getElem?_eq_getElem less)
      exact absurd (List.getElem?_eq_some_iff.mp is).1 (Nat.lt_irrefl _)
    · obtain ⟨type, type_is, rfl⟩ := WrittenBlock.family_at is
      obtain ⟨⟨count, is⟩, -⟩ := right.found_at type_is
      exact ⟨.int count, by simp [is], by simp [WrittenBlock.family, is]⟩
  · obtain ⟨l, items, rfl, fields_there, count, each⟩ := f
    refine ⟨l, items, rfl, hide_sees fields_there (by nofun), ?_, fun place family is => ?_⟩
    · rw [families_long, count, List.length_map]
      refine Nat.le_of_not_lt fun less => ?_
      obtain ⟨-, cases, is, -⟩ := right.found_at (List.getElem?_eq_getElem less)
      exact absurd (List.getElem?_eq_some_iff.mp is).1 (Nat.lt_irrefl _)
    · obtain ⟨type, type_is, rfl⟩ := WrittenBlock.family_at is
      obtain ⟨-, cases, cases_is, count⟩ := right.found_at type_is
      obtain ⟨item, item_is, l', rfl, there'⟩ := each place (cases.map (·.fields)) (by simp [cases_is])
      refine ⟨_, item_is, l', _, rfl, hide_sees there' (by nofun), by simp [WrittenBlock.family, count], fun at_ case is => ?_⟩
      obtain ⟨written_, case_is, rfl⟩ := by simpa [WrittenBlock.family, List.getElem?_mapIdx] using is
      have low : at_ < cases.length := by rw [count]; exact (List.getElem?_eq_some_iff.mp case_is).1
      exact ⟨.int cases[at_].fields, by simp [List.getElem?_eq_getElem low], by simp [fieldsFound, cases_is, List.getElem?_eq_getElem low]⟩
  · intro place family is
    obtain ⟨type, type_is, rfl⟩ := WrittenBlock.family_at is
    have low : place < results.length := by rw [ids_long]; exact (List.getElem?_eq_some_iff.mp type_is).1
    obtain ⟨l, is, there⟩ := ids_each place _ (List.getElem?_eq_getElem low) type type_is
    refine ⟨_, List.getElem?_eq_getElem low, l, _, is, there, by simp [WrittenBlock.family], fun at_ case is => ?_⟩
    obtain ⟨written_, case_is, rfl⟩ := by simpa [WrittenBlock.family, List.getElem?_mapIdx] using is
    exact ⟨.int (ids.getD (written.first place + (1 + at_)) 0), by rw [List.getElem?_map, List.getElem?_range (List.getElem?_eq_some_iff.mp case_is).1]; rfl, rfl⟩
rests_on Inducts.blocks

/-- What is hidden in two turns is hidden at once. -/
theorem hide_out {own : Nat → Bool} {out : Nat} {objects : List Object} : hide (withOut own out) objects = hide (· == out) (hide own objects) := by
  refine List.ext_getElem? fun place => ?_
  simp only [hide, withOut, List.getElem?_mapIdx, Option.map_map]
  congr 1; funext object
  by_cases a : own place <;> by_cases b : place == out <;> simp [a, b]
theorem shift_items {one two : List Object} (sees : Sees one two) {list : List Value} {value : Value} (h : Items one list value) : Items two list value := let ⟨l, is, at_⟩ := h; ⟨l, is, sees at_ (by nofun)⟩
/-- What these terms name comes to none of these ids, as the lists tell. -/
def Rests.Clear (rests : Rests) (terms : List Term) (ids : List Int) : Prop := ∀ used, Uses terms used → ∀ id ∈ ids, ¬ rests.Finds used id
/-- `block_declarations`: none of its ids is a promise its own types rest on. -/
theorem block_declarations_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {r : Roll} (enrolled : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects) (writes : Writes (hide r.own state.objects) written w) (levelled : Levelled (hide r.own state.objects) levels w) (named : Items (hide r.own state.objects) (names.map .text) levels)
    (ids_ : Items (hide r.own state.objects) (ids.map .int) i) (enough : ids.length = written.first written.types.length) :
    Calls (checking depth) (key% "block_declarations (Environment, InductiveBlock, list<int>) -> list<Declaration>") [.object r.record, w, i] state (Right fun value after => ∃ objects', after = { state with objects := objects' } ∧ Sees state.objects objects' ∧ Sees (hide r.own state.objects) (hide r.own objects') ∧ (∃ rests, r.keeps rests ∧ rests.Clear written.terms ids) ∧
      ∃ types nesting made plain frame found taken facts, ∃ k cases_ : Value, ∃ groups : List (List Value), Inducted world names written types nesting made plain frame found taken ∧ Inducts (hide r.own objects') levels k written (written.constants names ids) nesting made plain frame found taken cases_ facts ∧
        Blocks (hide r.own objects') (written.block names ids frame.indices found taken.plain) facts ∧ Items (hide r.own objects') groups.flatten value ∧ groups.length = (written.declarations names ids frame.indices found).length ∧ (∀ (place : Nat) one group, (written.declarations names ids frame.indices found)[place]? = some one → groups[place]? = some group → Paired (Declares (hide r.own objects')) one group) ∧ (∀ group ∈ groups, Heads (hide r.own objects') facts group) ∧ AllHeld (hide r.own objects') (written.constants names ids) k) := by
  obtain ⟨locals, globals, origin, world'⟩ := state
  have ready := enrolled.ready equipped
  obtain ⟨address0, _, _, rfl, there0, _, families, rfl, families_there, families_long, families_each⟩ := id writes
  refine Calls.right (function := function% "block_declarations (Environment, InductiveBlock, list<int>) -> list<Declaration>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward types_written_told (own := r.own) (state := State.mk _ _ _ _) (by exact ready.old) (by exact writes)
  rintro _ _ ⟨more, rfl, given, ⟨terms_at, rfl, terms_there⟩, telling⟩
  straight [part_is (kept more (hide_sees there0 (by nofun))), List.lookup]
  onward written_family_list_item _ (State.mk _ _ _ _) (by exact kept more (hide_sees families_there (by nofun)))
  rintro first _ ⟨rfl, among, -⟩
  obtain ⟨place, first_at⟩ := List.getElem?_of_mem among
  have low : place < written.types.length := by rw [← families_long]; exact (List.getElem?_eq_some_iff.mp first_at).1
  obtain ⟨_, same, _, name, _, _, rfl, first_there, -⟩ := families_each place _ (List.getElem?_eq_getElem low)
  cases first_at.symm.trans same
  straight [part_is (kept more (hide_sees first_there (by nofun))), List.lookup]
  obtain ⟨before, before_known, now⟩ := (enrolled.grows (state := State.mk locals globals origin world') more rfl).enrolled.exactly
  obtain ⟨ids_at, rfl, ids_there⟩ := id ids_
  onward apart_from_is depth (.text name) (State.mk _ _ _ _) (by exact now) (by exact kept more (hide_sees ids_there (by nofun))) (by exact hide_sees terms_there (by nofun)) (by exact telling.seen hide_sees)
  rintro _ _ ⟨more', rfl, clear_⟩
  have clear_ : ∃ rests, r.keeps rests ∧ rests.Clear written.terms ids := ⟨before, before_known, clear_⟩
  have raw0 : Sees origin (origin ++ more ++ more') := by rw [List.append_assoc]; exact Sees.more _
  have sees0 : Sees (hide r.own origin) (hide r.own (origin ++ more ++ more')) := by rw [List.append_assoc]; exact hide_grows ready.old _
  replace ready := (ready.more more).more more'
  replace writes := writes.seen sees0
  replace levelled := levelled.seen sees0
  replace named := shift_items sees0 named
  replace ids_ := shift_items sees0 ids_
  clear there0 families_there families_each first_there first_at
  generalize origin ++ more ++ more' = objects at *
  generalize r.own = own at *
  obtain ⟨address, T, items, same, there, listed, long, -⟩ := id (writes.levelled levelled)
  cases same
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  refine (family_list_count _ (by exact hide_sees listed (by nofun)) _).mpr ?_
  straight [long]
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  refine Calls.new (range_list 1 written.types.length written.types.length (by omega) _ _ (by simp [Ranges])) ?_
  rintro _ more1 ⟨P, rfl, places_there⟩
  generalize objects1_is : objects ++ [Object.record "Range" [("from", .int 1), ("last", .int written.types.length)]] ++ more1 = objects1 at places_there ⊢
  have ready1 : Ready world own (.object r.record) globals objects1 := by rw [← objects1_is]; exact (ready.more _).more _
  have raw1 : Sees objects objects1 := by rw [← objects1_is, List.append_assoc]; exact Sees.more _
  have sees1 : Sees (hide own objects) (hide own objects1) := by rw [← objects1_is, List.append_assoc]; exact hide_grows ready.old _
  straight []
  onward made_ints (own := own) (state := State.mk _ _ _ _) (by exact ready1.old) (fun place _ value => value = .int (1 + written.first place)) (fun _ is => is) (by exact places_there) (by
    intro place item is now own' _ _ old' sees
    obtain ⟨low, rfl⟩ := ints_place is
    exact first_told old' (writes.seen (Sees.then sees1 sees)) low)
  rintro F _ ⟨more2, rfl, firsts_⟩
  rw [ints_long] at firsts_
  have firsts_ : Items (hide own (objects1 ++ more2)) written.firsts F := firsts_.is
  have ready2 := ready1.more more2
  have raw2 : Sees objects (objects1 ++ more2) := Sees.then raw1 (Sees.more _)
  have sees2 : Sees (hide own objects) (hide own (objects1 ++ more2)) := Sees.then sees1 (hide_grows ready1.old _)
  have places_there := kept more2 places_there
  generalize objects1 ++ more2 = objects2 at firsts_ ready2 raw2 sees2 places_there ⊢
  straight []
  onward made_terms (own := own) (state := State.mk _ _ _ _) (by exact ready2.old) (fun place objects value => Held objects (written.constant names ids place) value) (fun sees is => is.seen sees) (by exact places_there) (by
    intro place item is now own' _ _ old' sees
    obtain ⟨low, rfl⟩ := ints_place is
    exact constant_told old' (writes.seen (Sees.then sees2 sees)) (levelled.seen (Sees.then sees2 sees)) (shift_items (Sees.then sees2 sees) named) (shift_items (Sees.then sees2 sees) ids_) (shift_items sees firsts_) enough low)
  rintro K _ ⟨more3, rfl, constants_⟩
  rw [ints_long] at constants_
  have constants_ : AllHeld (hide own (objects2 ++ more3)) (written.constants names ids) K := by
    obtain ⟨l, results, rfl, there, count, told⟩ := constants_
    refine ⟨l, results, rfl, there, by simp [WrittenBlock.constants, count], fun place term is => ?_⟩
    have low : place < results.length := by rw [count]; simpa [WrittenBlock.constants] using (List.getElem?_eq_some_iff.mp is).1
    obtain rfl : written.constant names ids place = term := by simpa [WrittenBlock.constants, List.getElem?_range (count ▸ low)] using is
    exact ⟨_, List.getElem?_eq_getElem low, told place _ (List.getElem?_eq_getElem low)⟩
  have ready3 := ready2.more more3
  have raw3 : Sees objects (objects2 ++ more3) := Sees.then raw2 (Sees.more _)
  have sees3 : Sees (hide own objects) (hide own (objects2 ++ more3)) := Sees.then sees2 (hide_grows ready2.old _)
  have firsts_ := shift_items (hide_grows ready2.old more3) firsts_
  have places_there := kept more3 places_there
  generalize objects2 ++ more3 = objects3 at firsts_ constants_ ready3 raw3 sees3 places_there ⊢
  straight []
  refine Calls.passes (inductive_checked_goes whole owned _ (state := State.mk _ _ _ _) ready3 (writes.seen sees3) (levelled.seen sees3) (shift_items sees3 named) constants_ (by simp [WrittenBlock.constants, WrittenBlock.constant, Term.loose]) (by simp [WrittenBlock.constants])) (by easily) ?_
  rintro value _ ⟨objects4, rfl, raw4, sees4, types, nesting, made, plain, frame, found, taken, inducted, ⟨old_ids, inducts⟩, new_⟩
  have facts_is : ∃ facts, value = .object facts := let ⟨facts, _, _, _, _, _, _, _, is, _⟩ := inducts; ⟨facts, is⟩
  obtain ⟨facts, rfl⟩ := facts_is
  obtain ⟨fields, facts_there, ided⟩ := inducts.ided
  have open_ := (hidden_at facts_there (by nofun)).1
  have onto4 : Sees (hide own objects) (hide (· == facts) (hide own objects4)) := fun {place object} at_ shown => shown_at (sees4 (sees3 at_ shown) shown) (by
    simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact shown (new_ _ _ rfl (sees3 at_ shown)))
  have keep4 : Sees (hide own objects3) (hide (· == facts) (hide own objects4)) := fun {place object} at_ shown => shown_at (sees4 at_ shown) (by
    simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact shown (new_ _ _ rfl at_))
  have apart4 : ∀ {place object}, objects3[place]? = some object → object ≠ .hidden → place ≠ facts := fun {place object} at_ shown is => by subst is; exact shown (new_ _ _ rfl (shown_at at_ open_))
  have places_there := raw4 places_there (by nofun)
  straight []
  have facts_raw := hide_sees facts_there (by nofun)
  have old_with {objects : List Object} (raw : Sees objects3 objects) : Old own objects := fun place is => let ⟨_, there, shown⟩ := ready3.stand place is; (List.getElem?_eq_some_iff.mp (raw there shown)).1
  have old4 : Old (withOut own facts) objects4 := fun place is => by
    simp only [withOut, Bool.or_eq_true, beq_iff_eq] at is
    rcases is with is | rfl
    · exact old_with raw4 place is
    · exact (List.getElem?_eq_some_iff.mp facts_raw).1
  onward made_places (own := withOut own facts) (state := State.mk _ _ _ _) (by exact old4) (written.case_ids ids)
    (fun sees is type at_ => shift_items sees (is type at_)) (by exact places_there) (by
    intro place item is now own' _ _ old' sees
    obtain ⟨low, rfl⟩ := ints_place is
    rw [hide_out] at sees
    refine Calls.rightly (ids_told old' (writes.seen (Sees.then onto4 sees)) (shift_items (Sees.then onto4 sees) ids_) (shift_items (Sees.then keep4 sees) firsts_) enough (List.getElem?_eq_getElem low)) ?_
    rintro value _ ⟨more, rfl, items⟩
    exact ⟨more, rfl, fun type is => by cases (List.getElem?_eq_getElem low).symm.trans is; exact items⟩)
  rintro I _ ⟨more5, rfl, ids_held⟩
  rw [ints_long] at ids_held
  straight [State.changed, kept more5 facts_raw]
  have low : facts < (objects4 ++ more5).length := by have := old4 facts (by simp [withOut]); simp; omega
  have hidden : hide (withOut own facts) ((objects4 ++ more5).set facts (.record "InductiveFacts" (replaced "cases" I fields))) = hide (withOut own facts) (objects4 ++ more5) := by
    have := State.hiding_set (places := withOut own facts) (state := State.mk [] [] (objects4 ++ more5) {}) (address := facts) (object := .record "InductiveFacts" (replaced "cases" I fields)) (by simp [withOut])
    exact congrArg State.objects this
  have facts_there' : (hide own ((objects4 ++ more5).set facts (.record "InductiveFacts" (replaced "cases" I fields))))[facts]? = some (.record "InductiveFacts" (replaced "cases" I fields)) := shown_at (List.getElem?_set_self low) open_
  have raw5 : Sees objects3 ((objects4 ++ more5).set facts (.record "InductiveFacts" (replaced "cases" I fields))) := fun at_ shown => by
    rw [List.getElem?_set_ne (Ne.symm (apart4 at_ shown))]; exact kept _ (raw4 at_ shown)
  have onto5 : Sees (hide (· == facts) (hide own objects4)) (hide (· == facts) (hide own ((objects4 ++ more5).set facts (.record "InductiveFacts" (replaced "cases" I fields))))) := by rw [← hide_out, ← hide_out, hidden]; exact hide_grows old4 _
  rw [← hidden, hide_out] at ids_held
  have inducts := ided _ _ onto5 facts_there'
  rw [show ("cases", I) :: List.filter (fun x => x.fst != "cases") fields = replaced "cases" I fields from rfl]
  generalize (objects4 ++ more5).set facts (.record "InductiveFacts" (replaced "cases" I fields)) = objects5 at onto5 raw5 inducts ids_held ⊢
  have old5 := old_with raw5
  have sees5 : Sees (hide own objects) (hide own objects5) := Sees.then (Sees.then onto4 onto5) hide_sees
  have keep5 : Sees (hide own objects3) (hide own objects5) := Sees.then (Sees.then keep4 onto5) hide_sees
  have ids_held : NewList written.types.length (written.case_ids ids) (hide own objects5) I := let ⟨l, results, is, there, count, told⟩ := ids_held; ⟨l, results, is, hide_sees there (by nofun), count, fun place value at_ type is => shift_items hide_sees (told place value at_ type is)⟩
  have blocks := inducts.blocks inducted (shift_items sees5 named) (constants_.seen keep5) ids_held
  obtain ⟨_, record, a, c, d, ix, g, rc, ⟨⟩, facts_there5, said5, _, rfl, writes_a, levelled_a, -, -, -, -, counts, -⟩ := id inducts
  replace writes_a := writes_a.seen (hide_sees (objects := hide own objects5))
  replace levelled_a := levelled_a.seen (hide_sees (objects := hide own objects5))
  have counts := (counts.seen (hide_sees (objects := hide own objects5)) fun _ _ is => is.seen hide_sees)
  obtain ⟨B, T', items', rfl, block_there, listed', long', -⟩ := writes_a.levelled levelled_a
  have long' : items'.length = written.types.length := by simpa [WrittenBlock.turned] using long'
  have block_is : record.lookup "block" = some (.object B) := said5 ("block", .object B) (by simp)
  straight [part_is (hide_sees facts_there5 (by nofun)), block_is, part_is (hide_sees block_there (by nofun)), List.lookup]
  refine (family_list_count _ (by exact hide_sees listed' (by nofun)) _).mpr ?_
  straight [long']
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  refine Calls.new (range_list 1 written.types.length written.types.length (by omega) _ _ (by simp [Ranges])) ?_
  rintro _ more6 ⟨P', rfl, places_there'⟩
  generalize objects6_is : objects5 ++ [Object.record "Range" [("from", .int 1), ("last", .int written.types.length)]] ++ more6 = objects6 at places_there' ⊢
  have raw6 : Sees objects5 objects6 := by rw [← objects6_is, List.append_assoc]; exact Sees.more _
  have old6 := old_with (Sees.then raw5 raw6)
  have sees6 : Sees (hide own objects5) (hide own objects6) := by rw [← objects6_is, List.append_assoc]; exact hide_grows old5 _
  straight []
  onward block_declared (own := own) (state := State.mk _ _ _ _) (by exact old6) (fun place objects group => ∀ type, written.types[place]? = some type → Paired (Declares objects) ((written.family names ids frame.indices found place type).declarations names type.type) group ∧ Heads objects (.object facts) group)
    (fun sees is type at_ => ⟨(is type at_).1.imp fun _ _ is => is.seen sees, (is type at_).2.seen sees⟩) (by exact places_there') (by
    intro place item is now own' _ _ old' sees
    obtain ⟨low, rfl⟩ := ints_place is
    have type_is := List.getElem?_eq_getElem low
    have sees : Sees (hide own objects5) _ := Sees.then sees6 sees
    refine Calls.rightly (type_told (at_ := place) (type := written.types[place].turned _) (id := ids.getD (written.first place) 0) (given := names.map .parameter) old' (writes_a.seen sees) (levelled_a.seen sees) (shift_items (Sees.then sees5 sees) named) (constants_.seen (Sees.then keep5 sees)) (sees facts_there5 (by nofun)) (said5 ("fields", g) (by simp))
      (counts.seen sees fun _ _ is => is.seen sees) (by simp [WrittenBlock.constants, WrittenBlock.constant, low]) (by simp [WrittenBlock.turned, type_is]; rfl) (by simpa [WrittenType.turned] using (inducted.found_at type_is).2)) ?_
    rintro value _ ⟨more, rfl, group, listed, paired, heads⟩
    refine ⟨more, rfl, group, listed, fun type is => ?_⟩
    cases type_is.symm.trans is
    refine ⟨?_, heads⟩
    refine Eq.mp (congrArg (Paired _ · group) ?_) paired
    · simp only [Family.declarations, WrittenBlock.family, WrittenType.turned, List.cons.injEq, true_and]
      refine List.ext_getElem? fun at_ => ?_
      simp only [List.getElem?_map, List.getElem?_mapIdx]
      cases written.types[place].cases[at_]? <;> rfl)
  rintro value _ ⟨more7, rfl, l, groups, rfl, listed, count, told⟩
  rw [ints_long] at count
  have sees7 : Sees (hide own objects5) (hide own (objects6 ++ more7)) := Sees.then sees6 (hide_grows old6 _)
  refine ⟨_, rfl, Sees.then raw0 (Sees.then (Sees.then raw3 raw5) (Sees.then raw6 (Sees.more _))), Sees.then sees0 (Sees.then sees5 sees7), clear_, types, nesting, made, plain, frame, found, taken, .object facts, K, I, groups, inducted, ?_, blocks.seen sees7, ⟨l, rfl, listed⟩, by simp [WrittenBlock.declarations, count], fun place one group is is' => ?_, ?_, (constants_.seen keep5).seen sees7⟩
  · refine inducts.again ?_ fun object is => sees7 is (by cases is.symm.trans facts_there5; nofun)
    rw [← hide_out, ← hide_out, ← objects6_is, List.append_assoc, List.append_assoc]
    refine hide_grows (fun place is => ?_) _
    simp only [withOut, Bool.or_eq_true, beq_iff_eq] at is
    rcases is with is | rfl
    · exact old5 place is
    · exact (List.getElem?_eq_some_iff.mp (hide_sees facts_there5 (by nofun))).1
  · obtain ⟨type, type_is, rfl⟩ := by simpa [WrittenBlock.declarations, List.getElem?_mapIdx] using is
    exact (told place group is' type type_is).1
  · intro group among
    obtain ⟨place, is⟩ := List.getElem?_of_mem among
    exact (told place group is _ (List.getElem?_eq_getElem (by rw [← count]; exact (List.getElem?_eq_some_iff.mp is).1))).2
rests_on block_declarations_goes
end Language.Kernel
