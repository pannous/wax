/- `making`'s loop over the types a block was given for its containers: the variables of their cases, and what each stands for. -/
import turnings
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types types' : List Term} {s : Site}

list_extended terms_list "list<Term>"
macro "sharing% " name:str place:(num)? : term => match place with
  | some place => `(variable% $name $place ∈ "making (Environment, InductiveFacts) -> Making")
  | none => `(variable% $name ∈ "making (Environment, InductiveFacts) -> Making")
macro "sharing_statement% " places:num+ : term => `(statement% $places* ∈ "making (Environment, InductiveFacts) -> Making")
/-- What the variables of `making` hold once the record is there. -/
def Knows (m facts c block types : Value) (written : Nat) (now : State) : Prop :=
  now.read (sharing% "m") = some m ∧ now.read (sharing% "facts") = some facts ∧ now.read (sharing% "c") = some c ∧ now.read (sharing% "block") = some block ∧ now.read (sharing% "types") = some types ∧ now.read (sharing% "written") = some (.int written)
/-- The record, the list of cases that stand and the map of containers change beside the checker. -/
noncomputable def filling (C R T : Nat) (p : Nat × Nat × Nat) (fields : List (String × Value)) (standing : List Value) (keys : List Int) (values slots : List Value) : List (Nat × Object) :=
  [(C, .list standing), (R, .record "Making" fields)] ++ mapped "map<int, Turned>" T p keys values slots
/-- The checker with these changing. -/
abbrev Site.fills (s : Site) (C R T : Nat) (p : Nat × Nat × Nat) : Site := s.with [C, R, T, p.1, p.2.1, p.2.2]

macro "knowing " is:term : tactic => `(tactic| exact ⟨by carried ($is).1, by carried ($is).2.1, by carried ($is).2.2.1, by carried ($is).2.2.2.1, by carried ($is).2.2.2.2.1, by carried ($is).2.2.2.2.2⟩)
theorem containers_filled (depth : Nat) (easy : post.easy) {block : WrittenBlock} {news : List Int} {nested : List Term} {base : List (List Term)} {written F t C R T : Nat} {p : Nat × Nat × Nat} {facts fields : List (String × Value)} {d b : Value} {items standing values slots : List Value} {keys : List Int} {state : State}
    (standing_is : fields.lookup "cases_standing" = some (.object C)) (turned_is : fields.lookup "turned" = some (.object T))
    (h : Beside world types s (filling C R T p fields standing keys values slots) state.objects) (knows : Knows (.object R) (.object F) (.object s.checker) b (.object t) written state)
    (facts_there : ((s.fills C R T p).seen state.objects)[F]? = some (.record "InductiveFacts" facts)) (nested_is : facts.lookup "nested" = some d)
    (nested_there : AllHeld ((s.fills C R T p).seen state.objects) nested d)
    (writes : Writes ((s.fills C R T p).seen state.objects) block b)
    (types_there : ((s.fills C R T p).seen state.objects)[t]? = some (.list items))
    (vary : ∀ (place : Nat) key, news[place]? = some key → ∃ item, items[written + place]? = some item ∧ Varies ((s.fills C R T p).seen state.objects) key item)
    (long : news.length = nested.length) (whole : block.types.length = written + nested.length) (fits : ∀ type ∈ block.types, ∀ case ∈ type.cases, Fit world types 0 case)
    (is : MapOf "map<int, Turned>" state.objects keys values T p) (says : Turnings ((s.fills C R T p).seen state.objects) [] keys values)
    (rows : Rowed ((s.fills C R T p).seen state.objects) base standing)
    (goes : ∀ locals types' objects' fields' adds standing' keys' values' slots', Since world types (s.fills C R T p) state.objects types' objects' → (∀ name, fields'.lookup name = fields.lookup name) →
      Beside world types' s (filling C R T p fields' standing' keys' values' slots') objects' → Knows (.object R) (.object F) (.object s.checker) b (.object t) written ⟨locals, state.globals, objects', state.world⟩ →
      Chained types (StoodIn news nested (block.types.drop written)) adds types' → adds.length = nested.length → MapOf "map<int, Turned>" objects' keys' values' T p →
      Turnings ((s.fills C R T p).seen objects') (adds.flatMap (·.containers)) keys' values' →
      Rowed ((s.fills C R T p).seen objects') (base ++ adds.map (·.cases.map .free)) standing' → post (.value .nothing) ⟨locals, state.globals, objects', state.world⟩) :
    does (checking depth) (sharing_statement% 9) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨m_is, facts_is, c_is, block_is, types_is, written_is⟩ := id knows
  obtain ⟨N, nested_items, rfl, nested_listed, nested_long, nested_each⟩ := nested_there
  obtain ⟨B, levels, _, rfl, block_there, Q, families, rfl, families_there, families_long, families_each⟩ := writes
  turning [facts_is, part_is (hide_sees facts_there (by nofun)), nested_is]
  refine (term_list_count _ (by exact hide_sees nested_listed (by nofun)) _).mpr ?_
  turning [↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine Meets.times (fun done now => ∃ types' objects' fields' adds standing' keys' values' slots', Since world types (s.fills C R T p) objects types' objects' ∧ (∀ name, fields'.lookup name = fields.lookup name) ∧ Beside world types' s (filling C R T p fields' standing' keys' values' slots') objects' ∧
      now.objects = objects' ∧ now.globals = globals ∧ now.world = world' ∧ now.read (sharing% "first·" 1) = some (.int 1) ∧ Knows (.object R) (.object F) (.object s.checker) (.object B) (.object t) written now ∧ Chained types (StoodIn news nested (block.types.drop written)) adds types' ∧ adds.length = done ∧
      MapOf "map<int, Turned>" objects' keys' values' T p ∧ Turnings ((s.fills C R T p).seen objects') (adds.flatMap (·.containers)) keys' values' ∧ Rowed ((s.fills C R T p).seen objects') (base ++ adds.map (·.cases.map .free)) standing') nested.length (by omega) ?_
      ⟨types, _, fields, [], standing, keys, values, slots, .here h.stands, fun _ => rfl, h, rfl, rfl, rfl, by carried rfl, by knowing knows, .none fun is => is, rfl, is, by simpa using says, by simpa using rows⟩ ?_
  · rintro done ⟨locals1, globals, objects1, world'⟩ within ⟨types1, _, fields1, adds, standing1, keys1, values1, slots1, since1, alike1, h1, rfl, rfl, rfl, first_is, knows1, chain, count, is1, says1, rows1⟩
    have all := fun objects => (show Knows (.object R) (.object F) (.object s.checker) (.object B) (.object t) written (State.mk locals1 globals objects world') from knows1)
    have m_is := fun objects => (all objects).1
    have facts_is := fun objects => (all objects).2.1
    have c_is := fun objects => (all objects).2.2.1
    have block_is := fun objects => (all objects).2.2.2.1
    have types_is := fun objects => (all objects).2.2.2.2.1
    have written_is := fun objects => (all objects).2.2.2.2.2
    have low : done < nested.length := by omega
    have type_is : block.types[written + done]? = some (block.types[written + done]'(by omega)) := List.getElem?_eq_getElem _
    generalize block.types[written + done]'(by omega) = type at type_is
    have stand_is := List.getElem?_eq_getElem low
    generalize nested[done] = stand at stand_is
    have key_is := List.getElem?_eq_getElem (show done < news.length by omega)
    generalize news[done] = key at key_is
    obtain ⟨type_item, type_item_is, address, name, header, _, rfl, type_there, -, cases_there⟩ := families_each _ _ type_is
    obtain ⟨stand_item, stand_item_is, stand_held⟩ := nested_each _ _ stand_is
    obtain ⟨key_item, key_item_is, key_varies⟩ := vary _ _ key_is
    turning [read_made, write_made, first_is, block_is, written_is, ↓(added _ _).calls, ↓(subtracted _ _).calls, part_is (hide_sees (since1.sees block_there (by nofun)) (by nofun)), List.lookup]
    onward written_family_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since1.sees families_there (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((written : Int) + (1 + ((done : Int) + 1) - 1) - 1).toNat = written + done by omega] at item_at
    cases type_item_is.symm.trans item_at
    turning [read_made, write_made, facts_is, m_is, part_is (hide_sees (since1.sees facts_there (by nofun)) (by nofun)), nested_is]
    onward term_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since1.sees nested_listed (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega] at item_at
    cases stand_item_is.symm.trans item_at
    turning [read_made, write_made]
    refine (turned_made _ _ _ _).mpr ?_
    obtain ⟨since2, h2⟩ := h1.makes [.record "Turned" [("container", stand_item), ("place", .int 0)]]
    have one2 : TurnedHeld ((s.fills C R T p).seen (objects1 ++ [.record "Turned" [("container", stand_item), ("place", .int 0)]])) ⟨stand, none⟩ (.object objects1.length) := ⟨_, stand_item, rfl, h1.stands.sees_new (Nat.le_refl _) (by simp), stand_held.seen (since1.then since2).sees⟩
    have is2 := is1.more [.record "Turned" [("container", stand_item), ("place", .int 0)]]
    turning [read_made, write_made, m_is, part_is (h2.is (place := R) (object := .record "Making" fields1) (by simp [filling])), alike1, turned_is, types_is, written_is, ↓(added _ _).calls]
    onward term_list_item _ (State.mk _ _ _ _) (by exact hide_sees ((since1.then since2).sees types_there (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((written : Int) + (1 + ((done : Int) + 1) - 1) - 1).toNat = written + done by omega] at item_at
    cases key_item_is.symm.trans item_at
    turning [read_made, write_made]
    onward variable_id_reads (State.mk _ _ _ _) (seen := (s.fills C R T p).seen _) (by exact hide_sees) (by exact key_varies.seen (since1.then since2).sees)
    rintro _ _ ⟨rfl, rfl⟩
    turning [read_made, write_made]
    onward turned_enters (container := ⟨stand, none⟩) (containers := adds.flatMap (·.containers)) (held := [(C, .list standing1), (R, .record "Making" fields1)]) _ (state := State.mk _ _ _ _) (by exact h2) (by exact is2) (by exact says1.seen since2.sees) (by exact one2)
    rintro _ _ ⟨objects3, keys3, values3, slots3, rfl, since3, h3, is3, says3⟩
    turning [read_made, write_made, part_is (hide_sees (((since1.then since2).then since3).sees type_there (by nofun)) (by nofun)), List.lookup, c_is]
    have since13 := (since1.then since2).then since3
    refine Calls.go (cases_added_goes (state := State.mk _ _ _ _) (by exact h3) (by exact cases_there.seen since13.sees fun _ _ => WritesCase.seen since13.sees) fun case among => since13.fits (fits type (List.mem_of_getElem? type_is) case among)) (by easily) ?_
    rintro _ _ ⟨types4, objects4, rfl, since4, h4, ids, out, results, rfl, out_there, results_long, ids_long, chain4, ids_vary⟩
    turning [read_made, write_made]
    refine (term_list_count _ (by exact hide_sees out_there (by nofun)) _).mpr ?_
    turning [↓(added _ _).calls, ↓(subtracted _ _).calls]
    let before := adds.flatMap (·.containers)
    let one : StandIn := ⟨key, stand, ids⟩
    refine Meets.times (fun inner now => ∃ objects' keys' values' slots', Since world types4 (s.fills C R T p) objects4 types4 objects' ∧ Beside world types4 s (filling C R T p fields1 standing1 keys' values' slots') objects' ∧
        now.objects = objects' ∧ now.globals = globals ∧ now.world = world' ∧ now.read (sharing% "first·" 1) = some (.int 1) ∧ now.read (sharing% "at·" 1) = some (.int (done + 1)) ∧ now.read (limitOf (sharing% "at·" 1)) = locals1.lookup (limitOf (sharing% "at·" 1)) ∧
        now.read (sharing% "first·" 2) = some (.int 1) ∧ now.read (sharing% "cases") = some (.object out) ∧ now.read (sharing% "added") = some (.int (1 + ((done : Int) + 1) - 1)) ∧
        Knows (.object R) (.object F) (.object s.checker) (.object B) (.object t) written now ∧ MapOf "map<int, Turned>" objects' keys' values' T p ∧
        Turnings ((s.fills C R T p).seen objects') (before ++ one.containers.take (inner + 1)) keys' values') ids.length (by omega) ?_
        ⟨_, keys3, values3, slots3, .here h4.stands, h4, rfl, rfl, rfl, by carried first_is, by carried rfl, by carried rfl, by carried rfl, by carried rfl, by carried rfl, by knowing knows1, is3.beside (held := [(C, .list standing1), (R, .record "Making" fields1)]) (held' := [(C, .list standing1), (R, .record "Making" fields1)]) h3 h4, by exact says3.seen since4.sees⟩ ?_
    · rintro inner ⟨locals5, globals, objects5, world'⟩ few ⟨_, keys5, values5, slots5, since5, h5, rfl, rfl, rfl, first_is5, at_is5, limit_is5, begins_is5, cases_is5, added_is5, knows5, is5, says5⟩
      have since15 := (since13.then since4).then since5
      have id_is := List.getElem?_eq_getElem few
      generalize ids[inner] = id at id_is
      obtain ⟨id_item, id_item_is, id_varies⟩ := ids_vary _ _ id_is
      have all5 := fun objects => (show Knows (.object R) (.object F) (.object s.checker) (.object B) (.object t) written (State.mk locals5 globals objects world') from knows5)
      have m_is5 := fun objects => (all5 objects).1
      have facts_is5 := fun objects => (all5 objects).2.1
      have cases_is5 := fun objects => (show (State.mk locals5 globals objects world').read (sharing% "cases") = some (.object out) from cases_is5)
      turning [read_made, write_made, begins_is5, added_is5, facts_is5, ↓(added _ _).calls, ↓(subtracted _ _).calls, part_is (hide_sees (since15.sees facts_there (by nofun)) (by nofun)), nested_is]
      onward term_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since15.sees nested_listed (by nofun)) (by nofun))
      rintro item _ ⟨rfl, -, item_at⟩
      have item_at := item_at (by omega)
      rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega] at item_at
      cases stand_item_is.symm.trans item_at
      turning [read_made, write_made]
      refine (turned_made _ _ _ _).mpr ?_
      obtain ⟨since6, h6⟩ := h5.makes [.record "Turned" [("container", stand_item), ("place", .int (1 + ((inner : Int) + 1) - 1))]]
      have one6 : TurnedHeld ((s.fills C R T p).seen (objects5 ++ [.record "Turned" [("container", stand_item), ("place", .int (1 + ((inner : Int) + 1) - 1))]])) ⟨stand, some inner⟩ (.object objects5.length) :=
        ⟨_, stand_item, rfl, (h5.stands.sees_new (Nat.le_refl _) (List.getElem?_concat_length)).trans (by rw [show (1 + ((inner : Int) + 1) - 1) = ((inner + 1 : Nat) : Int) by omega]), stand_held.seen (since15.then since6).sees⟩
      have is6 := is5.more [.record "Turned" [("container", stand_item), ("place", .int (1 + ((inner : Int) + 1) - 1))]]
      turning [read_made, write_made, m_is5, part_is (h6.is (place := R) (object := .record "Making" fields1) (by simp [filling])), alike1, turned_is, cases_is5]
      onward term_list_item _ (State.mk _ _ _ _) (by exact hide_sees ((since5.then since6).sees out_there (by nofun)) (by nofun))
      rintro item _ ⟨rfl, -, item_at⟩
      have item_at := item_at (by omega)
      rw [show (1 + ((inner : Int) + 1) - 1 - 1).toNat = inner by omega] at item_at
      cases id_item_is.symm.trans item_at
      turning [read_made, write_made]
      onward variable_id_reads (State.mk _ _ _ _) (seen := (s.fills C R T p).seen _) (by exact hide_sees) (by exact id_varies.seen (since5.then since6).sees)
      rintro _ _ ⟨rfl, rfl⟩
      turning [read_made, write_made]
      onward turned_enters (container := ⟨stand, some inner⟩) (containers := before ++ one.containers.take (inner + 1)) (held := [(C, .list standing1), (R, .record "Making" fields1)]) _ (state := State.mk _ _ _ _) (by exact h6) (by exact is6) (by exact says5.seen since6.sees) (by exact one6)
      rintro _ _ ⟨objects7, keys7, values7, slots7, rfl, since7, h7, is7, says7⟩
      turning [read_made, write_made]
      refine ⟨⟨_, (since5.then since6).then since7, keys7, values7, ⟨slots7, h7⟩, rfl, by carried first_is5, by carried at_is5, by carried limit_is5, by carried begins_is5, by carried (cases_is5 objects5), by carried added_is5, by knowing knows5, is7, ?_⟩, by carried rfl⟩
      have next : one.containers.take (inner + 1 + 1) = one.containers.take (inner + 1) ++ [(id, ⟨stand, some inner⟩)] := by
        rw [List.take_add_one]; simp [StandIn.containers, one, id_is]
      rw [next, ← List.append_assoc]; exact says7
    · rintro ⟨locals5, globals, objects5, world'⟩ ⟨_, keys5, values5, slots5, since5, h5, rfl, rfl, rfl, first_is5, at_is5, limit_is5, begins_is5, cases_is5, added_is5, knows5, is5, says5⟩
      have m_is5 := fun globals objects world => (show Knows (.object R) (.object F) (.object s.checker) (.object B) (.object t) written (State.mk locals5 globals objects world) from knows5).1
      have cases_is5 := fun globals objects world => (show (State.mk locals5 globals objects world).read (sharing% "cases") = some (.object out) from cases_is5)
      turning [read_made, write_made, m_is5, part_is (h5.is (place := R) (object := .record "Making" fields1) (by simp [filling])), alike1, standing_is, cases_is5]
      obtain ⟨since6, h6⟩ := h5.makes [.list [.object out]]
      onward terms_list_extended (State.mk _ _ _ _) (a := C) (b := objects5.length) (Nat.ne_of_lt (List.getElem?_eq_some_iff.mp (h5.is (place := C) (object := .list standing1) (by simp [filling]))).1) (by exact h6.is (place := C) (object := .list standing1) (by simp [filling])) (by exact List.getElem?_concat_length)
      rintro _ _ ⟨rfl, rfl⟩
      obtain ⟨since7, h7⟩ := Beside.changes_at [] (place := C) (old := .list standing1) (by exact h6) (.list (standing1 ++ [.object out])) (by nofun)
      turning [read_made, write_made, m_is5]
      rw [changed_is (h7.is (place := R) (object := .record "Making" fields1) (by simp [filling])) _ _ _ rfl]
      obtain ⟨since8, h8⟩ := Beside.changes_at [(C, .list (standing1 ++ [.object out]))] (place := R) (old := .record "Making" fields1) (by exact h7) (.record "Making" (replaced "cases_standing" (.object C) fields1)) (by nofun)
      have since48 : Since world types4 (s.fills C R T p) objects4 types4 _ := ((since5.then since6).then since7).then since8
      have since18 := (since13.then since4).then since48
      have row : AllHeld ((s.fills C R T p).seen _) (ids.map .free) (.object out) := ⟨out, results, rfl, since48.sees out_there (by nofun), by simpa using results_long, fun place term is => by
        rw [List.getElem?_map] at is
        obtain ⟨id, id_is, rfl⟩ := Option.map_eq_some_iff.mp is
        obtain ⟨item, item_is, varies⟩ := ids_vary place id id_is
        exact ⟨item, item_is, (varies.seen since48.sees).held⟩⟩
      refine ⟨by nofun, ⟨types4, _, since18, replaced "cases_standing" (.object C) fields1, fun name => ?_, adds ++ [one], standing1 ++ [.object out], keys5, values5, ⟨slots5, by exact h8⟩, rfl, rfl, rfl, by exact first_is5, by exact knows5, .next chain ⟨count ▸ key_is, count ▸ stand_is, type, by rw [List.getElem?_drop, count]; exact type_is, ids_long, chain4⟩ fun is => is, by simp [count], ?_, ?_, ?_⟩, by exact at_is5, by exact limit_is5⟩
      · rw [lookup_replaced]; split
        · next is => rw [is, standing_is]
        · exact alike1 name
      · exact is5.beside (held := [(C, .list standing1), (R, .record "Making" fields1)]) (held' := [(C, .list (standing1 ++ [.object out])), (R, .record "Making" (replaced "cases_standing" (.object C) fields1))]) h5 h8
      · have all : one.containers.take (ids.length + 1) = one.containers := List.take_of_length_le (by simp [StandIn.containers, one])
        rw [all] at says5
        rw [show (adds ++ [one]).flatMap (·.containers) = before ++ one.containers by simp [before]]
        exact says5.seen ((since6.then since7).then since8).sees
      · rw [show base ++ (adds ++ [one]).map (·.cases.map Term.free) = base ++ adds.map (·.cases.map Term.free) ++ [ids.map Term.free] by simp [one]]
        exact (rows1.seen ((((since2.then since3).then since4).then since48)).sees).next row
  · rintro ⟨locals1, _, _, _⟩ ⟨types1, objects1, fields1, adds, standing1, keys1, values1, slots1, since1, alike1, h1, rfl, rfl, rfl, -, knows1, chain, count, is1, says1, rows1⟩
    turning []
    exact goes locals1 types1 _ fields1 adds standing1 keys1 values1 slots1 since1 alike1 h1 knows1 chain count is1 says1 rows1
rests_on containers_filled
end Language.Kernel
