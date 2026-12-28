/- The recursors of a block: `recursors_made` (wax/kernel/recursors.wax). -/
import recursor_told
import making_all
import knotted
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {m : Making} {block : WrittenBlock} {counts : List Nat} {anywhere : Bool} {r : Nat} {fields : List (String × Value)}

/-! ### The environment beside a checker of its own -/

/-- The environment stands while every object stands as it was. -/
theorem Ready.seen {own : Nat → Bool} {environment : Value} {shared : List (String × Value)} {objects objects' : List Object} (h : Ready world own environment shared objects) (raw : Sees objects objects') : Ready world own environment shared objects' := by
  have sees : Sees (hide own objects) (hide own objects') := fun there shown => let ⟨open_, there⟩ := hidden_at there shown; shown_at (raw there shown) open_
  refine ⟨fun address is => let ⟨object, there, shown⟩ := h.stand address is; ⟨object, raw there shown, shown⟩, ?_, h.rows.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.constants.seen sees⟩
  have back : ∀ after, Shows (rolled own objects') (hide own objects') after → Shows (rolled own objects) (hide own objects) after := fun after shows => ⟨Sees.then sees shows.sees, fun one among => by
    obtain ⟨object, there, shown⟩ := h.stand _ (rolled_is among).1
    cases (rolled_is among).2.symm.trans there
    exact shows.2 _ (rolled_has (rolled_is among).1 (raw there shown))⟩
  obtain ⟨address, fields, log, items, rfl, there, log_is, listed, each, speaks, map, keys, values, places, map_is, mapped⟩ := h.tells
  exact ⟨address, fields, log, items, rfl, fun _ shows => there _ (back _ shows), log_is, fun _ shows => listed _ (back _ shows), fun id value high is => let ⟨declared, known, says, founds⟩ := each id value high is; ⟨declared, known, says.seen sees, founds.seen sees⟩, speaks.seen sees back,
    map, keys, values, places, map_is, fun _ shows => mapped _ (back _ shows)⟩
/-- What stood before a checker was made stands beside it as it was. -/
theorem Beside.outlasts {own : Nat → Bool} {objects objects' : List Object} (h : Beside world types s held objects') 
    (outside : ∀ address object, own address = true → objects[address]? = some object → (address, object) ∈ s.outside) (sees : Sees (hide own objects) ((s.by held).seen objects')) : Sees objects objects' := fun {address object} there shown => by
  cases is : own address
  · exact hide_sees (sees (shown_at there is) shown) shown
  · exact h.stands.checking.naming.2 _ (outside address object is there)
rests_on Ready.seen
rests_on Beside.outlasts

/-! ### The recursors, listed -/

theorem RecursorMade.still {cases_ : List (Term × Minor)} {names : List String} {ids : List Int} {k : Bool} {place : Nat} {type : Term} {facts : Recursor} {types0 : List Term} (h : RecursorMade world m block counts cases_ names ids k place types0 types type facts) (later : Later (typedBy types) (typedBy types')) :
    RecursorMade world m block counts cases_ names ids k place types0 types' type facts := by
  obtain ⟨before, ⟨types1, indices, major, enters, grown, new, known, count, turns, made, levels, turned, head⟩, fits, shared, k_is, counted, ⟨rules_long, rules⟩, ⟨cases_long, cases_⟩⟩ := h
  exact ⟨before, ⟨types1, indices, major, enters, fun is => later (grown is), new, later known, count, turns.later later, made, levels, turned.later later, head⟩, fits.still later, shared, k_is, counted, ⟨rules_long, fun at_ one rule is is' => let ⟨turns, fits_⟩ := rules at_ one rule is is'; ⟨turns.later later, fits_.still later⟩⟩,
    ⟨cases_long, fun at_ one id is is' => let ⟨made, levels, turned, head⟩ := cases_ at_ one id is is'; ⟨made, levels, turned.later later, head⟩⟩⟩
/-- The recursor of the type at this place, as `recursor_made` declares it. -/
def RecursorAt (world : World) (m : Making) (block : WrittenBlock) (counts : List Nat) (made : List (List (Term × Minor))) (names : List String) (ids : List Int) (k : Bool) (place : Nat) (types : List Term) (objects : List Object) (type : Term) (facts : Recursor) (value : Value) : Prop :=
  ∃ cases_ types0, made[place]? = some cases_ ∧ RecursorMade world m block counts cases_ names ids k place types0 types type facts ∧ ∃ address name l x f, value = .object address ∧ objects[address]? = some (.record "Declaration" [("name", .text name), ("levels", l), ("type", x), ("kind", .case (case% "Recursor") [f])]) ∧
    Items objects (names.map .text) l ∧ Held objects type x ∧ Recurs objects f facts
/-- These are the recursors of the block's types, in their order. -/
def Recursors (world : World) (m : Making) (block : WrittenBlock) (counts : List Nat) (made : List (List (Term × Minor))) (names : List String) (ids : List Int) (k : Bool) (results : List Value) (types : List Term) (objects : List Object) : Prop :=
  ∀ (place : Nat) value, results[place]? = some value → ∃ type facts, RecursorAt world m block counts made names ids k place types objects type facts value
theorem RecursorAt.still {made : List (List (Term × Minor))} {names : List String} {ids : List Int} {k : Bool} {place : Nat} {objects objects' : List Object} {type : Term} {facts : Recursor} {value : Value} (h : RecursorAt world m block counts made names ids k place types objects type facts value) (later : Later (typedBy types) (typedBy types')) (sees : Sees objects objects') :
    RecursorAt world m block counts made names ids k place types' objects' type facts value := by
  obtain ⟨cases_, types0, is, right, address, name, l, x, f, rfl, there, ⟨list, rfl, named⟩, hx, recurs⟩ := h
  exact ⟨cases_, types0, is, right.still later, address, name, _, x, f, rfl, sees there (by nofun), ⟨list, rfl, sees named (by nofun)⟩, hx.seen sees, recurs.seen sees⟩
rests_on RecursorAt.still
theorem Recursors.lasts {made : List (List (Term × Minor))} {names : List String} {ids : List Int} {k : Bool} : Lasting (Recursors world m block counts made names ids k) := fun later sees h place value at_ => let ⟨type, facts, is⟩ := h place value at_; ⟨type, facts, is.still later sees⟩

list_maps recursors_listed int_list "int" declaration_list "Declaration" followed
macro "making_all% " : term => `(key% "recursors_made (Environment, InductiveFacts, list<int>) -> list<Declaration>")
variable {types0 : List Term} {objects0 : List Object} {R T : Nat} {p : Nat × Nat × Nat} {keys : List Int} {values slots : List Value} {backs : Backs world s m types0 objects0 R T p fields keys values slots} {made : List (List (Term × Minor))} {names : List String} {ids : List Int}
/-- `recursor_made` for every type of the block. -/
theorem all_recursors_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {k : Bool} {list : Nat} {state : State} (now : backs.Now types held state.objects) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields)
    (mades : SharesMade m made names ids ((s.by held).seen state.objects) fields) (recurring : Recurring world types m block made names ids)
    (k_is : ∃ f facts, fields.lookup "facts" = some (.object f) ∧ ((s.by held).seen state.objects)[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "k" = some (.truth k))
    (listed : ((s.by held).seen state.objects)[list]? = some (.list (ints 1 made.length))) :
    Calls (checking depth) (key% "map (list<int>, (int) -> Declaration) -> list<Declaration>") [.object list, .function (key% "λ (fn λ<Making>, int) -> Declaration" ∈ "recursors_made (Environment, InductiveFacts, list<int>) -> list<Declaration>") [(variable% "m" ∈ "recursors_made (Environment, InductiveFacts, list<int>) -> list<Declaration>", .object R)]] state
      (ComesBeside world types s held state fun types' objects value => ∃ out results, value = .object out ∧ objects[out]? = some (.list results) ∧ results.length = made.length ∧ Recursors world m block counts made names ids k results types' objects) := by
  refine Calls.beside_so (recursors_listed (depth := depth) (Recursors world m block counts made names ids k) Recursors.lasts (state := state) now.beside listed (by intro place item at_; simp at at_) ?_) ?_
  · intro less low out results item types' after at_ h' globals_ world_ grown sees told
    obtain ⟨within, rfl⟩ := ints_at at_
    obtain ⟨more, rfl⟩ := grown
    have later : Later (typedBy types) (typedBy (types ++ more)) := typedBy_later _ _
    have now' : backs.Now (types ++ more) ((out, .list results) :: held) after.objects := ⟨h', fun one among => List.mem_cons_of_mem _ (now.within one among), Sees.then now.sees sees, fun is => later (now.later is)⟩
    have few : results.length < made.length := by omega
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
    straight []
    ending recursor_made_goes whole owned depth (state := State.mk _ _ _ _) (by exact now') (by exact shares.seen sees fun is => is.still later) (by exact mades.seen sees) (recurring.still later) (List.getElem?_eq_getElem few) (let ⟨f, facts, a, b, c⟩ := k_is; ⟨f, facts, a, sees b (by nofun), c⟩)
    rintro value _ ⟨types2, objects2, rfl, since2, h2, name, type, facts, right, says⟩
    refine ⟨types2, objects2, rfl, since2, h2, fun place other at_other => ?_⟩
    rcases Nat.lt_or_ge place results.length with before | after_
    · rw [List.getElem?_append_left before] at at_other
      exact Recursors.lasts since2.extends since2.sees told place other at_other
    · have := (List.getElem?_eq_some_iff.mp at_other).1
      obtain rfl : place = results.length := by simp at this; omega
      obtain rfl : value = other := by simpa using at_other
      obtain ⟨address, l, x, f, says⟩ := says
      exact ⟨type, facts, _, _, List.getElem?_eq_getElem few, right, address, name, l, x, f, says⟩
  · rintro types1 objects1 value _ _ ⟨out, results, rfl, there1, long1, told⟩
    exact ⟨out, results, rfl, there1, by simpa [ints] using long1, told⟩
rests_on all_recursors_goes

/-! ### The type of each checked, in a checker of its own -/

macro "recursors% " name:str : term => `(variable% $name ∈ "recursors_made (Environment, InductiveFacts, list<int>) -> list<Declaration>")
macro "recursors_statement% " places:num+ : term => `(statement% $places* ∈ "recursors_made (Environment, InductiveFacts, list<int>) -> list<Declaration>")
/-- What the check of a declaration's type reads of its record. -/
def Typable (names : List String) (objects : List Object) (type : Term) (value : Value) : Prop := ∃ address name l x k, value = .object address ∧ objects[address]? = some (.record "Declaration" [("name", .text name), ("levels", l), ("type", x), ("kind", k)]) ∧
  Items objects (names.map .text) l ∧ Held objects type x ∧ type.Known []
theorem recursors_checked (whole : world.Whole) (depth : Nat) {own : Nat → Bool} {e : Value} {list : Nat} {items : List Value} {asked : List Term} {names : List String} {state : State} {post : Post} (easy : post.easy) (e_is : state.read (recursors% "e") = some e) (made_is : state.read (recursors% "made") = some (.object list))
    (ready : Ready world own e state.globals state.objects) (listed : (hide own state.objects)[list]? = some (.list items)) (each : ∀ (place : Nat) value, items[place]? = some value → ∃ type, asked[place]? = some type ∧ Typable names (hide own state.objects) type value)
    (goes : ∀ locals objects', Sees state.objects objects' → (∀ (place : Nat) type, place < items.length → asked[place]? = some type → ∃ types level, Ranks world (typedBy types) type level) → locals.lookup (recursors% "made") = some (.object list) →
      post (.value .nothing) ⟨locals, state.globals, objects', state.world⟩) : does (checking depth) (recursors_statement% 3) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  have walks (value : Value) : Gives exported (key% "walked (list<Declaration>) -> list<Declaration>") [value] value := by word_does []
  have grows {objects' : List Object} (raw : Sees objects objects') : Sees (hide own objects) (hide own objects') := fun there shown => let ⟨open_, there⟩ := hidden_at there shown; shown_at (raw there shown) open_
  turning [made_is, ↓(walks _).calls]
  refine (declaration_list_count _ (by exact hide_sees listed (by nofun)) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => Sees objects now.objects ∧ now.globals = globals ∧ now.world = world' ∧ now.read (recursors% "e") = some e ∧ now.read (recursors% "made") = some (.object list) ∧ now.read (recursors% "held·") = some (.object list) ∧
      ∀ (place : Nat) type, place < done → asked[place]? = some type → ∃ types level, Ranks world (typedBy types) type level) _ rfl ?_
      ⟨fun there _ => there, rfl, rfl, by carried e_is, by carried made_is, by carried rfl, by omega⟩ ?_⟩
  · rintro done ⟨locals1, _, objects1, _⟩ within ⟨raw, rfl, rfl, e_is, made_is, held_is, before⟩
    turning [held_is]
    onward declaration_list_item _ _ (by exact raw (hide_sees listed (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at item_at
    obtain ⟨type, type_is, address, name, l, x, k, rfl, there, named, hx, fits⟩ := each done item item_at
    have there1 := raw (hide_sees there (by nofun)) (by nofun)
    turning [read_made, write_made, e_is, part_is there1, List.lookup]
    onward checker_comes (own := own) (state := State.mk _ _ _ _) (by exact ready.seen raw) (by exact let ⟨a, is, at_⟩ := named; ⟨a, is, grows raw at_ (by nofun)⟩)
    rintro _ _ ⟨s, more, rfl, -, -, shares, rfl, stands, sees, outside⟩
    have raw2 : Sees objects (objects1 ++ more) := Sees.then raw (Sees.more _)
    have h2 : Beside world [] s [] (objects1 ++ more) := .nothing (Stands.with_fewer (places := s.beside) stands (by simp) (by simp))
    have to2 : Sees (hide own objects1) ((s.by []).seen (objects1 ++ more)) := Sees.then sees (Site.with_sees (places := s.beside) (fewer := []) (by simp))
    turning [read_made, write_made, part_is (raw2 (hide_sees there (by nofun)) (by nofun)), List.lookup]
    onward Beside.level_known whole depth (state := State.mk _ _ _ _) (by exact h2) (by exact shares.symm) (by exact hx.seen (Sees.then (grows raw) to2)) (by exact fits)
    rintro _ _ ⟨types3, objects3, rfl, since3, h3, level, rfl, ranks, -⟩
    have raw3 : Sees objects1 objects3 := h3.outlasts outside (Sees.then to2 since3.sees)
    turning []
    refine ⟨⟨Sees.then raw raw3, by carried e_is, by carried made_is, by carried held_is, fun place other low at_ => ?_⟩, by carried rfl, by carried rfl⟩
    rcases Nat.lt_or_ge place done with low' | high
    · exact before place other low' at_
    · obtain rfl : place = done := by omega
      cases type_is.symm.trans at_
      exact ⟨types3, level, ranks⟩
  · rintro ⟨locals1, _, objects1, _⟩ ⟨raw, rfl, rfl, e_is, made_is, held_is, before⟩
    exact goes locals1 objects1 raw before made_is
rests_on recursors_checked
end Language.Kernel
