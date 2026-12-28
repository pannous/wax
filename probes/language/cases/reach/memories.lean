/- The checker's memories: maps from ints. What is asked of one is that every value it holds is good; what its slots say matters only for speed,
   for the key is compared before a value is taken. -/
import changing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ### The slots of a map -/

/-- Every one an int. -/
def AllInts (items : List Value) : Prop := ∀ item ∈ items, ∃ n, item = .int n
/-- Every one a place counted from 1, or 0 for none. -/
def AllPlaces (items : List Value) : Prop := ∀ item ∈ items, ∃ n : Nat, item = .int n
theorem AllPlaces.set {items : List Value} (h : AllPlaces items) (place n : Nat) : AllPlaces (items.set place (.int n)) := by
  intro item is; rcases List.mem_or_eq_of_mem_set is with is | rfl
  · exact h _ is
  · exact ⟨_, rfl⟩
theorem listed_there {state : State} {address : Nat} {items : List Value} (inside : address < state.objects.length) : (state.listed address items).objects[address]? = some (.list items) := by simp [State.listed, inside]
theorem listed_apart {state : State} {address other : Nat} {items : List Value} (apart : address ≠ other) : (state.listed address items).objects[other]? = state.objects[other]? := by simp [State.listed, apart]
theorem read_listed {state : State} {address : Nat} {items : List Value} {key : String} : (state.listed address items).read key = state.read key := rfl
theorem listed_listed {state : State} {address : Nat} {items others : List Value} : (state.listed address items).listed address others = state.listed address others := by simp [State.listed]

macro "slotting% " name:str : term => `(variable% $name ∈ "key_slotted (list<int>, list<int>, int) -> ø")
theorem slotted_is (depth : Nat) {slots keys place : Nat} {taken ints : List Value} (state : State) (there : state.objects[slots]? = some (.list taken)) (keys_there : state.objects[keys]? = some (.list ints)) (all : AllPlaces taken) (keyed : AllInts ints) :
    Calls (checking depth) (key% "key_slotted (list<int>, list<int>, int) -> ø") [.object slots, .object keys, .int place] state (Right fun _ after => ∃ more, AllPlaces more ∧ after = state.listed slots more) := by
  refine Calls.right (function := function% "key_slotted (list<int>, list<int>, int) -> ø") (by rfl) (by rfl) (by rfl) fun depth _ => ?_
  straight []
  onward int_list_item _ _ (by exact keys_there)
  rintro key after ⟨rfl, item, -⟩
  obtain ⟨key, rfl⟩ := keyed _ item
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  straight [↓counts]
  onward slot_whole _ _ _
  rintro at_ after ⟨rfl, whole⟩
  straight []
  refine Meets.turns (fun now => (∃ at_, now.read (slotting% "at") = some at_ ∧ Whole at_) ∧ now.read (slotting% "slots") = some (.object slots) ∧ now.read (slotting% "place") = some (.int place) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ _ ?_
  · rintro ⟨locals, _, _, _⟩ ⟨⟨at_, at_is, whole⟩, slots_is, place_is, rfl, rfl, rfl⟩
    turning [at_is, slots_is]
    onward position_whole whole _
    rintro _ after ⟨rfl, place_, rfl⟩
    turning []
    onward int_list_item _ _ (by exact there)
    rintro found after ⟨rfl, item, -⟩
    obtain ⟨found, rfl⟩ := all _ item
    turning [↓(differ _ _).calls, at_is, slots_is, place_is, ↓counts]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · onward next_whole whole _
      rintro _ after ⟨rfl, next, rfl⟩
      turning [at_is, slots_is, place_is, ↓counts, ↓(subtracted _ _).calls, ↓(anded _ _).calls]
      exact .int _
    · turning [at_is, slots_is, place_is]
      onward position_whole whole _
      rintro _ after ⟨rfl, last_place, rfl⟩
      turning []
      onward int_list_set _ _ _ (by exact there)
      rintro _ after ⟨place, -, rfl⟩
      turning []
      exact ⟨_, all.set place _, rfl⟩
  · exact ⟨⟨at_, by reads, whole⟩, by reads, by reads, rfl, rfl, rfl⟩

/-! ### A map -/

/-- Among these objects the value is a map whose keys are these ints and whose values are these. -/
def MapOf (kind : String) (objects : List Object) (keys : List Int) (values : List Value) (map : Nat) (places : Nat × Nat × Nat) : Prop :=
  objects[map]? = some (.record kind [("keys", .object places.1), ("values", .object places.2.1), ("slots", .object places.2.2)]) ∧
  objects[places.1]? = some (.list (keys.map .int)) ∧ objects[places.2.1]? = some (.list values) ∧ (∃ slots, AllPlaces slots ∧ objects[places.2.2]? = some (.list slots)) ∧
  places.1 ≠ places.2.1 ∧ places.1 ≠ places.2.2 ∧ places.2.1 ≠ places.2.2 ∧ keys.length = values.length

macro "indexing% " name:str : term => `(variable% $name ∈ "index_of (list<int>, int) -> int")
/-- A key's place, counted from 1, or 0 when it has none that was found. -/
def Placed (keys : List Int) (key : Int) (value : Value) : Prop := ∃ at_ : Int, value = .int at_ ∧ (at_ ≠ 0 → 0 < at_ ∧ keys[(at_ - 1).toNat]? = some key)
theorem ints_index {keys : List Int} {address : Nat} (key : Int) (state : State) (there : state.objects[address]? = some (.list (keys.map .int))) :
    Calls exported (key% "index_of (list<int>, int) -> int") [.object address, .int key] state (Right fun value after => after = state ∧ Placed keys key value) := by
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  refine Calls.plainly (function := _) (by rfl) (by rfl) ?_
  straight [↓counts, ↓(subtracted _ _).calls, ↓(added _ _).calls]
  refine Meets.each (fun done now => now.read (indexing% "xs") = some (.object address) ∧ now.read (indexing% "item") = some (.int key) ∧ now.read (indexing% "first·") = some (.int 1) ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects)
    keys.length rfl ?_ ⟨by reads, by reads, by reads, rfl, rfl, rfl⟩ ?_
  · rintro done ⟨locals, _, _, _⟩ within ⟨xs_is, item_is, first_is, rfl, rfl, rfl⟩
    turning [xs_is, item_is, first_is, ↓(subtracted _ _).calls, ↓(added _ _).calls]
    onward int_list_item _ _ (by exact there)
    rintro found after ⟨rfl, -, item⟩
    have item := item (by omega)
    rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega, List.getElem?_map, List.getElem?_eq_getElem within] at item
    obtain rfl : .int keys[done] = found := by simpa using item
    turning [item_is, xs_is, first_is, ↓(same_ints _ _).calls]
    refine ⟨fun same => ⟨_, rfl, fun _ => ⟨by omega, ?_⟩⟩, fun _ => ?_⟩
    · rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega, List.getElem?_eq_getElem within, same]
    · simp [limitOf]
  · rintro ⟨locals, _, _, _⟩ ⟨xs_is, item_is, first_is, rfl, rfl, rfl⟩
    turning []
    exact ⟨0, rfl, by simp⟩
theorem empty_is {address : Nat} {items : List Value} (state : State) (there : state.objects[address]? = some (.list items)) (post : Post) : Calls exported (key% "empty (list<int>) -> bool") [.object address] state post ↔ post (.value (.truth items.isEmpty)) state := by
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  straight [↓counts, ↓(same_ints _ _).calls]
  cases items <;> rfl
theorem int_taken {keys : List Int} {place : Int} {found : Value} (item : Item (keys.map .int) place found) : ∃ key, found = .int key ∧ (0 < place → keys[(place - 1).toNat]? = some key) := by
  obtain ⟨is, at_⟩ := item
  obtain ⟨key, -, rfl⟩ := List.mem_map.mp is
  exact ⟨key, rfl, fun high => by simpa using at_ high⟩

theorem AllPlaces.dropLast {items : List Value} (h : AllPlaces items) : AllPlaces items.dropLast := fun _ is => h _ (List.dropLast_subset _ is)
theorem AllPlaces.more {items : List Value} (h : AllPlaces items) (n : Nat) : AllPlaces (items ++ [.int n]) := by
  intro item is; rcases List.mem_append.mp is with is | is
  · exact h _ is
  · exact ⟨n, by simpa using is⟩
theorem wanted_is (count : Nat) (state : State) : Calls exported (key% "slots_wanted (int) -> int") [.int count] state (Right fun value after => after = state ∧ ∃ size : Int, value = .int size) := by
  have from_ : Gives exported (key% "INDEXED_FROM () -> int") [] (.int 8) := by word_does []
  refine Calls.plainly (function := _) (by rfl) (by rfl) ?_
  straight [↓from_.calls, ↓(at_most _ _).calls, ↓(multiplied _ _).calls]
  intro _
  refine Meets.loop (fun rest now => ∃ size : Int, 0 < size ∧ rest = (2 * count - size).toNat ∧ now.read (variable% "size" ∈ "slots_wanted (int) -> int") = some (.int size) ∧ now.read (variable% "count" ∈ "slots_wanted (int) -> int") = some (.int count) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ _ _ ⟨16, by omega, rfl, by reads, by reads, rfl, rfl, rfl⟩
  rintro rest ⟨locals, _, _, _⟩ ⟨size, high, is, size_is, count_is, rfl, rfl, rfl⟩
  turning [size_is, count_is, ↓(multiplied _ _).calls, ↓(below _ _).calls]
  exact fun _ => by omega

/-- What stands at the other places, and all else but the variables, is as it was. -/
structure Elsewhere (state after : State) (places : List Nat) : Prop where
  locals : after.locals = state.locals
  globals : after.globals = state.globals
  world : after.world = state.world
  count : after.objects.length = state.objects.length
  same : ∀ address, address ∉ places → after.objects[address]? = state.objects[address]?
theorem Elsewhere.none {state : State} {places : List Nat} : Elsewhere state state places := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Elsewhere.listed {state after : State} {places : List Nat} (h : Elsewhere state after places) {address : Nat} (among : address ∈ places) (items : List Value) : Elsewhere state (after.listed address items) places :=
  ⟨h.locals, h.globals, h.world, by simp [State.listed, h.count], fun other apart => by rw [listed_apart (by rintro rfl; exact apart among), h.same _ apart]⟩

theorem set_there {objects : List Object} {address : Nat} {object : Object} (there : objects[address]? = some object) : objects.set address object = objects := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp there; exact List.set_getElem_self inside
/-- What stands while the slots are filled anew. -/
def Reslotting (named : String × String × String) (state : State) (places : Nat × Nat × Nat) (size : Int) (now : State) : Prop :=
  (now.read named.1 = some (.object places.2.2) ∧ now.read named.2.1 = some (.object places.1) ∧ now.read named.2.2 = some (.int size) ∧ now.globals = state.globals ∧ now.world = state.world) ∧
    ∃ more, AllPlaces more ∧ now.objects = state.objects.set places.2.2 (.list more)
theorem Reslotting.there (state : State) {ints : List Value} (more : List Value) {places : Nat × Nat × Nat} (inside : places.2.2 < state.objects.length) (apart : places.1 ≠ places.2.2) (keys_there : state.objects[places.1]? = some (.list ints)) :
    (state.objects.set places.2.2 (.list more))[places.2.2]? = some (.list more) ∧ (state.objects.set places.2.2 (.list more))[places.1]? = some (.list ints) ∧
    (∀ now post, now.objects = state.objects.set places.2.2 (.list more) → (Calls exported (key% "# (list<int>) -> int") [.object places.2.2] now post ↔ post (.value (.int more.length)) now)) ∧
    ∀ now post, now.objects = state.objects.set places.2.2 (.list more) → (Calls exported (key% "# (list<int>) -> int") [.object places.1] now post ↔ post (.value (.int ints.length)) now) := by
  have there : (state.objects.set places.2.2 (.list more))[places.2.2]? = some (.list more) := by simp [inside]
  have keyed_there : (state.objects.set places.2.2 (.list more))[places.1]? = some (.list ints) := by simp [apart.symm, keys_there]
  exact ⟨there, keyed_there, fun now post same => int_list_count now (by rw [same]; exact there) post, fun now post same => int_list_count now (by rw [same]; exact keyed_there) post⟩

/-- These keys and values are the ones before, but that this key has this value. -/
def Entered (keys : List Int) (values : List Value) (key : Int) (value : Value) (keys' : List Int) (values' : List Value) : Prop :=
  ∀ (place : Nat) k v, keys'[place]? = some k → values'[place]? = some v → (keys[place]? = some k ∧ values[place]? = some v) ∨ (k = key ∧ v = value)
theorem Entered.added {keys : List Int} {values : List Value} {key : Int} {value : Value} (one : keys.length = values.length) : Entered keys values key value (keys ++ [key]) (values ++ [value]) := by
  intro place k v at_ gives
  rcases Nat.lt_trichotomy place keys.length with less | rfl | more
  · rw [List.getElem?_append_left less] at at_; rw [List.getElem?_append_left (one ▸ less)] at gives; exact .inl ⟨at_, gives⟩
  · rw [one] at gives; simp at at_ gives; exact .inr ⟨at_.symm, gives.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_
theorem Entered.replaced {keys : List Int} {values : List Value} {key : Int} {value : Value} {at_ : Nat} (is : keys[at_]? = some key) : Entered keys values key value keys (values.set at_ value) := by
  intro place k v there gives
  by_cases same : at_ = place
  · subst same; rw [is] at there; cases there
    rw [List.getElem?_set_self'] at gives
    cases old : values[at_]? <;> simp [old] at gives
    exact .inr ⟨rfl, gives.symm⟩
  · rw [List.getElem?_set_ne same] at gives; exact .inl ⟨there, gives⟩

section
variable {kind : String} {objects : List Object} {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat}
theorem MapOf.apart (is : MapOf kind objects keys values map places) : map ≠ places.1 ∧ map ≠ places.2.1 ∧ map ≠ places.2.2 := by
  obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, -⟩ := is
  refine ⟨?_, ?_, ?_⟩ <;> intro same <;> rw [same] at map_there <;> simp_all
theorem MapOf.added (is : MapOf kind objects keys values map places) (value : Value) (key : Int) :
    MapOf kind ((objects.set places.1 (.list (keys.map .int ++ [.int key]))).set places.2.1 (.list (values ++ [value]))) (keys ++ [key]) (values ++ [value]) map places := by
  obtain ⟨a, b, c⟩ := is.apart
  obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, one, two, three, length⟩ := is
  have inside := (List.getElem?_eq_some_iff.mp keys_there).1
  have inside' := (List.getElem?_eq_some_iff.mp values_there).1
  exact ⟨by simp [a.symm, b.symm, map_there], by simp [one.symm, inside], by simp [inside'], ⟨slots, all, by simp [two, three, slots_there]⟩, one, two, three, by simp [length]⟩
theorem MapOf.slotted (is : MapOf kind objects keys values map places) {more : List Value} (all : AllPlaces more) : MapOf kind (objects.set places.2.2 (.list more)) keys values map places := by
  obtain ⟨a, b, c⟩ := is.apart
  obtain ⟨map_there, keys_there, values_there, ⟨slots, _, slots_there⟩, one, two, three, length⟩ := is
  have inside := (List.getElem?_eq_some_iff.mp slots_there).1
  exact ⟨by simp [c.symm, map_there], by simp [two.symm, keys_there], by simp [three.symm, values_there], ⟨more, all, by simp [inside]⟩, one, two, three, length⟩
theorem MapOf.replaced (is : MapOf kind objects keys values map places) (value : Value) (place : Nat) : MapOf kind (objects.set places.2.1 (.list (values.set place value))) keys (values.set place value) map places := by
  obtain ⟨a, b, c⟩ := is.apart
  obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, one, two, three, length⟩ := is
  have inside := (List.getElem?_eq_some_iff.mp values_there).1
  exact ⟨by simp [b.symm, map_there], by simp [one.symm, keys_there], by simp [inside], ⟨slots, all, by simp [three, slots_there]⟩, one, two, three, by simp [length]⟩
end

/-- The map gives this value for this key. -/
def Holds (keys : List Int) (values : List Value) (key : Int) (value : Value) : Prop := ∃ place : Nat, keys[place]? = some key ∧ values[place]? = some value
/-- The rules for maps to values of this type: `terms_held_keys`, `_held_values`, `_held_slots`, `_place`, `_reslotted`, `_set`. -/
syntax "map_words " ident ident str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(map_words $name $list $value) => do
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    let listing (part : String) := mkIdentFrom list (list.getId.appendAfter part)
    let v := value.getString
    let kind := Syntax.mkStrLit s!"map<int, {v}>"
    let keys_key := Syntax.mkStrLit s!"held_keys (map<int, {v}>) -> list<int>"
    let values_key := Syntax.mkStrLit s!"held_values (map<int, {v}>) -> list<{v}>"
    let slots_key := Syntax.mkStrLit s!"held_slots (map<int, {v}>) -> list<int>"
    let place_key := Syntax.mkStrLit s!"key_place (map<int, {v}>, int) -> int"
    let reslotted_key := Syntax.mkStrLit s!"reslotted (map<int, {v}>, bool) -> ø"
    let set_key := Syntax.mkStrLit s!"set ({v}, map<int, {v}>, int) -> ø"
    `(theorem $(named "_held_keys") {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (state : State) (is : MapOf $kind state.objects keys values map places) (post : Post) : Calls exported (key% $keys_key) [.object map] state post ↔ post (.value (.object places.1)) state := by
        refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
        body_does [State.part, Object.fields, is.1]
      theorem $(named "_held_values") {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (state : State) (is : MapOf $kind state.objects keys values map places) (post : Post) : Calls exported (key% $values_key) [.object map] state post ↔ post (.value (.object places.2.1)) state := by
        refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
        body_does [State.part, Object.fields, is.1]
      theorem $(named "_held_slots") {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (state : State) (is : MapOf $kind state.objects keys values map places) (post : Post) : Calls exported (key% $slots_key) [.object map] state post ↔ post (.value (.object places.2.2)) state := by
        refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
        body_does [State.part, Object.fields, is.1]
      theorem $(named "_place") (depth : Nat) {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : Int) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $place_key) [.object map, .int key] state
            (Right fun value after => after = state ∧ Placed keys key value) := by
        obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, -⟩ := id is
        have placed_nowhere : Placed keys key (.int 0) := ⟨0, rfl, by simp⟩
        refine Calls.right (function := function% $place_key) (by rfl) (by rfl) (by rfl) fun depth _ => ?_
        have keys_is := fun locals post => $(named "_held_keys") (State.mk locals state.globals state.objects state.world) is post
        have slots_is := fun locals post => $(named "_held_slots") (State.mk locals state.globals state.objects state.world) is post
        have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) slots_there post
        have empty := fun locals post => empty_is (State.mk locals state.globals state.objects state.world) slots_there post
        straight [↓keys_is, ↓slots_is, ↓counts, ↓empty]
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · onward ints_index key _ (by exact keys_there)
          rintro value after ⟨rfl, is⟩
          straight []
          exact is
        onward slot_whole _ _ _
        rintro at_ after ⟨rfl, whole⟩
        straight []
        onward position_whole whole _
        rintro _ after ⟨rfl, place, rfl⟩
        straight []
        onward int_list_item _ _ (by exact slots_there)
        rintro found after ⟨rfl, item, -⟩
        obtain ⟨found, rfl⟩ := all _ item
        straight []
        refine Meets.turns (fun now => (∃ at_, now.read (variable% "at" ∈ $place_key) = some at_ ∧ Whole at_) ∧ (∃ place : Nat, now.read (variable% "place" ∈ $place_key) = some (.int place)) ∧ now.read (variable% "slots" ∈ $place_key) = some (.object places.2.2) ∧
          now.read (variable% "keys" ∈ $place_key) = some (.object places.1) ∧ now.read (variable% "key" ∈ $place_key) = some (.int key) ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ _ ?_
        · rintro ⟨locals, _, _, _⟩ ⟨⟨at_, at_is, whole⟩, ⟨place, place_is⟩, slots_is, keys_is, key_is, rfl, rfl, rfl⟩
          turning [at_is, place_is, slots_is, keys_is, key_is, ↓(differ _ _).calls]
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · onward int_list_item _ _ (by exact keys_there)
            rintro found after ⟨rfl, item⟩
            obtain ⟨found, rfl, there⟩ := int_taken item
            turning [at_is, place_is, slots_is, keys_is, key_is, ↓(same_ints _ _).calls]
            refine ⟨fun same => ⟨_, rfl, fun _ => ⟨by omega, same ▸ there (by omega)⟩⟩, fun _ => ?_⟩
            onward next_whole whole _
            rintro _ after ⟨rfl, next, rfl⟩
            turning [at_is, place_is, slots_is, keys_is, key_is, ↓counts, ↓(subtracted _ _).calls, ↓(anded _ _).calls]
            onward position_whole (.int _) _
            rintro _ after ⟨rfl, place, rfl⟩
            turning [slots_is]
            onward int_list_item _ _ (by exact slots_there)
            rintro found after ⟨rfl, item, -⟩
            obtain ⟨found, rfl⟩ := all _ item
            turning [slots_is, keys_is, key_is]
            exact ⟨.int _, found, rfl⟩
          · turning [placed_nowhere]
        · exact ⟨⟨at_, by reads, whole⟩, ⟨found, by reads⟩, by reads, by reads, by reads, rfl, rfl, rfl⟩
      abbrev $(named "_reslotting") : String × String × String := (variable% "slots" ∈ $reslotted_key, variable% "keys" ∈ $reslotted_key, variable% "size" ∈ $reslotted_key)
      theorem $(named "_reslotted") (depth : Nat) {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (one_more : Bool) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $reslotted_key) [.object map, .truth one_more] state (Right fun _ after => ∃ more, AllPlaces more ∧ after = state.listed places.2.2 more) := by
        obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, -, apart, -⟩ := id is
        have inside : places.2.2 < state.objects.length := (List.getElem?_eq_some_iff.mp slots_there).1
        have keyed : AllInts (keys.map .int) := by intro item is; obtain ⟨key, -, rfl⟩ := List.mem_map.mp is; exact ⟨key, rfl⟩
        refine Calls.right (function := function% $reslotted_key) (by rfl) (by rfl) (by rfl) fun depth _ => ?_
        have keys_is := fun locals post => $(named "_held_keys") (State.mk locals state.globals state.objects state.world) is post
        have slots_is := fun locals post => $(named "_held_slots") (State.mk locals state.globals state.objects state.world) is post
        have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) slots_there post
        have key_counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) keys_there post
        straight [↓keys_is, ↓slots_is, ↓key_counts]
        onward wanted_is _ _
        rintro _ after ⟨rfl, size, rfl⟩
        straight [↓counts, ↓(above _ _).calls, ↓(same_ints _ _).calls]
        refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ?_⟩, fun _ => ?_⟩
        · have key_counts := fun locals => key_counts locals
          straight [↓key_counts]
          onward slotted_is _ _ (by exact slots_there) (by exact keys_there) all keyed
          rintro _ after ⟨more, all, rfl⟩
          straight []
          exact ⟨more, all, rfl⟩
        all_goals
          refine Meets.turns (Reslotting ($(named "_reslotting")) state places size) ?_ _ ⟨⟨by reads, by reads, by reads, rfl, rfl⟩, slots, all, (set_there slots_there).symm⟩
          rintro ⟨locals, _, _, _⟩ ⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, rfl⟩
          obtain ⟨there, keyed_there, counts, key_counts⟩ := Reslotting.there state more inside apart keys_there
          turning [slots_is, size_is, ↓counts, ↓(above _ _).calls]
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · onward int_list_pop _ (by exact there)
            rintro _ after rfl
            turning []
            exact ⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, _, all.dropLast, by simp [State.listed]⟩
          turning [slots_is, size_is, ↓counts, ↓(subtracted _ _).calls, ↓(added _ _).calls]
          refine Meets.times (fun _ now => Reslotting ($(named "_reslotting")) state places size now ∧ now.read (variable% "first·" 1 ∈ $reslotted_key) = some (.int 0)) more.length ?_ ?_ ?_ ?_
          · omega
          · clear all there keyed_there counts key_counts slots_is keys_is size_is
            rintro done ⟨locals, _, _, _⟩ _ ⟨⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, rfl⟩, first_is⟩
            obtain ⟨there, keyed_there, counts, key_counts⟩ := Reslotting.there state more inside apart keys_there
            turning [slots_is, first_is, ↓(subtracted _ _).calls, ↓(added _ _).calls]
            onward position_whole (.int _) _
            rintro _ after ⟨rfl, place, rfl⟩
            turning [slots_is]
            onward int_list_set _ _ _ (by exact there)
            rintro _ after ⟨place, -, rfl⟩
            turning []
            exact ⟨⟨⟨⟨by reads [read_listed, slots_is], by reads [read_listed, keys_is], by reads [read_listed, size_is], rfl, rfl⟩, _, all.set place 0, by simp [State.listed, write_objects]⟩, by reads [read_listed, first_is]⟩, by reads [read_listed], by reads [read_listed]⟩
          · exact ⟨⟨⟨by reads [slots_is], by reads [keys_is], by reads [size_is], rfl, rfl⟩, more, all, rfl⟩, by reads⟩
          clear all there keyed_there counts key_counts slots_is keys_is size_is
          rintro ⟨locals, _, _, _⟩ ⟨⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, rfl⟩, -⟩
          turning [slots_is]
          refine Meets.turns (Reslotting ($(named "_reslotting")) state places size) ?_ _ ⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, rfl⟩
          clear all slots_is keys_is size_is
          rintro ⟨locals, _, _, _⟩ ⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, rfl⟩
          obtain ⟨there, keyed_there, counts, key_counts⟩ := Reslotting.there state more inside apart keys_there
          turning [slots_is, size_is, ↓counts, ↓(below _ _).calls]
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · onward int_list_add _ _ (by exact there)
            rintro _ after rfl
            turning []
            exact ⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, _, all.more 0, by simp [State.listed]⟩
          turning [keys_is, size_is, ↓key_counts, ↓(above _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls]
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · refine Meets.times (fun _ now => Reslotting ($(named "_reslotting")) state places size now ∧ now.read (variable% "first·" 2 ∈ $reslotted_key) = some (.int 1)) keys.length ?_ ?_ ?_ ?_
            · rfl
            · clear all there keyed_there counts key_counts slots_is keys_is size_is
              rintro done ⟨locals, _, _, _⟩ _ ⟨⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, rfl⟩, first_is⟩
              obtain ⟨there, keyed_there, counts, key_counts⟩ := Reslotting.there state more inside apart keys_there
              turning [slots_is, keys_is, first_is, ↓(subtracted _ _).calls, ↓(added _ _).calls]
              rw [show 1 + ((done : Int) + 1) - 1 = ((done + 1 : Nat) : Int) by omega]
              onward slotted_is _ _ (by exact there) (by exact keyed_there) all keyed
              rintro _ after ⟨more, all, rfl⟩
              turning []
              exact ⟨⟨⟨⟨by reads [read_listed, slots_is], by reads [read_listed, keys_is], by reads [read_listed, size_is], rfl, rfl⟩, _, all, by simp [State.listed, write_objects]⟩, by reads [read_listed, first_is]⟩, by reads [read_listed], by reads [read_listed]⟩
            · exact ⟨⟨⟨by reads [slots_is], by reads [keys_is], by reads [size_is], rfl, rfl⟩, more, all, rfl⟩, by reads⟩
            clear all there keyed_there counts key_counts slots_is keys_is size_is
            rintro ⟨locals, _, _, _⟩ ⟨⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, rfl⟩, -⟩
            turning []
            exact ⟨more, all, rfl⟩
          · exact ⟨more, all, rfl⟩
      theorem $(named "_set") (depth : Nat) {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (value : Value) (key : Int) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $set_key) [value, .object map, .int key] state
            (Right fun _ after => Elsewhere state after [places.1, places.2.1, places.2.2] ∧ ∃ keys' values', MapOf $kind after.objects keys' values' map places ∧ Entered keys values key value keys' values') := by
        obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, one, two, three, length⟩ := id is
        refine Calls.right (function := function% $set_key) (by rfl) (by rfl) (by rfl) fun depth _ => ?_
        have keys_is := fun locals post => $(named "_held_keys") (State.mk locals state.globals state.objects state.world) is post
        have values_is := fun locals post => $(named "_held_values") (State.mk locals state.globals state.objects state.world) is post
        straight []
        onward $(named "_place") _ _ _ is
        rintro _ after ⟨rfl, at_, rfl, found⟩
        straight [↓values_is, ↓keys_is, ↓(same_ints _ _).calls]
        refine ⟨fun _ => ?_, fun some_ => ?_⟩
        · onward int_list_add _ _ (by exact keys_there)
          rintro _ after rfl
          straight []
          straight [State.listed]
          have values_still : (state.objects.set places.1 (.list (keys.map .int ++ [.int key])))[places.2.1]? = some (.list values) := by simp [one, values_there]
          onward $(listing "_add") _ _ (by exact values_still)
          rintro _ after rfl
          straight [State.listed]
          have after_ : MapOf $kind ((state.objects.set places.1 (.list (keys.map .int ++ [.int key]))).set places.2.1 (.list (values ++ [value]))) (keys ++ [key]) (values ++ [value]) map places :=
            is.added value key
          onward $(named "_reslotted") _ true _ (by exact after_)
          rintro _ after ⟨more, all, rfl⟩
          straight [State.listed]
          refine ⟨⟨rfl, rfl, rfl, by simp, fun other apart => ?_⟩, _, _, after_.slotted all, .added length⟩
          simp at apart
          simp [Ne.symm apart.1, Ne.symm apart.2.1, Ne.symm apart.2.2]
        · obtain ⟨high, found⟩ := found some_
          straight [↓(subtracted _ _).calls, ↓(position (at_ - 1) (by omega)).calls]
          onward $(listing "_set") _ _ _ (by exact values_there)
          rintro _ after ⟨place, where_, rfl⟩
          straight [State.listed]
          obtain rfl := where_ (by omega)
          refine ⟨⟨rfl, rfl, rfl, by simp, fun other apart => ?_⟩, _, _, is.replaced _ _, .replaced found⟩
          simp at apart
          simp [Ne.symm apart.2.1])
/-- The value of a key that is there. -/
syntax "map_taken " ident ident str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(map_taken $name $list $value) => do
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    let listing (part : String) := mkIdentFrom list (list.getId.appendAfter part)
    let v := value.getString
    let kind := Syntax.mkStrLit s!"map<int, {v}>"
    let taken_key := Syntax.mkStrLit s!"# (map<int, {v}>, int) -> {v}"
    `(theorem $(named "_taken") (depth : Nat) {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : Int) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $taken_key) [.object map, .int key] state (Right fun value after => after = state ∧ Holds keys values key value) := by
        have values_is := fun locals post => $(named "_held_values") (State.mk locals state.globals state.objects state.world) is post
        refine Calls.right (function := function% $taken_key) (by rfl) (by rfl) (by rfl) fun depth _ => ?_
        straight []
        onward $(named "_place") _ _ _ is
        rintro _ after ⟨rfl, at_, rfl, found⟩
        straight [↓values_is, ↓(same_ints _ _).calls]
        refine ⟨fun _ => ⟨raises_never (by rfl), by easily⟩, fun some_ => ?_⟩
        obtain ⟨high, found⟩ := found some_
        onward $(listing "_item") _ _ (by exact is.2.2.1)
        rintro value after ⟨rfl, -, there⟩
        straight []
        exact ⟨_, found, there high⟩)
/-- The value of a key, or nothing. -/
syntax "map_get " ident ident str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(map_get $name $list $value) => do
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    let listing (part : String) := mkIdentFrom list (list.getId.appendAfter part)
    let v := value.getString
    let kind := Syntax.mkStrLit s!"map<int, {v}>"
    let get_key := Syntax.mkStrLit s!"get (map<int, {v}>, int) -> {v}?"
    `(theorem $(named "_get") (depth : Nat) {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : Int) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $get_key) [.object map, .int key] state (Right fun value after => after = state ∧ (value = .nothing ∨ Holds keys values key value)) := by
        have values_is := fun locals post => $(named "_held_values") (State.mk locals state.globals state.objects state.world) is post
        refine Calls.right (function := function% $get_key) (by rfl) (by rfl) (by rfl) fun depth _ => ?_
        straight []
        onward $(named "_place") _ _ _ is
        rintro _ after ⟨rfl, at_, rfl, found⟩
        straight [↓values_is, ↓(above _ _).calls]
        intro high
        obtain ⟨-, found⟩ := found (by omega)
        onward $(listing "_item") _ _ (by exact is.2.2.1)
        rintro value after ⟨rfl, -, there⟩
        straight []
        exact .inr ⟨_, found, there high⟩)
/-- Whether a key is there. -/
syntax "map_has " ident ident str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(map_has $name $_ $value) => do
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    let v := value.getString
    let kind := Syntax.mkStrLit s!"map<int, {v}>"
    let has_key := Syntax.mkStrLit s!"has (map<int, {v}>, int) -> bool"
    `(theorem $(named "_has") (depth : Nat) {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : Int) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $has_key) [.object map, .int key] state (Right fun value after => after = state ∧ ∃ b, value = .truth b ∧ (b = true → key ∈ keys)) := by
        refine Calls.right (function := function% $has_key) (by rfl) (by rfl) (by rfl) fun depth _ => ?_
        straight []
        onward $(named "_place") _ _ _ is
        rintro _ after ⟨rfl, at_, rfl, found⟩
        straight [↓(above _ _).calls]
        exact fun high => List.mem_of_getElem? (found (by omega)).2)
map_words terms term_list "Term"
map_words truths bool_list "bool"
map_words places places_list "list<int>"
map_words keeps kept_list "list<Kept>"
map_taken terms term_list "Term"
map_has terms term_list "Term"
map_has truths bool_list "bool"
map_get places places_list "list<int>"
map_get keeps kept_list "list<Kept>"
rests_on keeps_get
rests_on terms_set
rests_on keeps_set
rests_on terms_taken
rests_on truths_has
end Language.Kernel
