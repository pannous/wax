/- The checker's memories: maps from ints and from texts. What is asked of one is that every value it holds is good; what its slots say matters only for speed,
   for the key is compared before a value is taken. -/
import slotting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ### The slots of a map -/

/-- The types of a map's keys, each with the value a key is held as. -/
class Keyed (κ : Type) where
  held : κ → Value
  /-- the slot a key is looked for at first, among so many -/
  slot : κ → Int → Value
@[default_instance, reducible] noncomputable instance keyed_int : Keyed Int := ⟨.int, fun n size => (int_slot_fixed n size).choose⟩
@[reducible] noncomputable instance keyed_text : Keyed String := ⟨.text, fun t size => (text_slot_fixed t size).choose⟩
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

/-! ### The search for a key -/

/-- The slot reached from a first one in so many steps. -/
def walk (size start : Int) : Nat → Int
  | 0 => start
  | steps + 1 => bitsAnd (walk size start steps + 1) (size - 1)
/-- Where in the list a slot is read, one below 0 from the end. -/
def cell (size at_ : Int) : Nat := (if at_ < 0 then at_ + size else at_).toNat
/-- From this slot the search comes to this place, past no empty slot. -/
def Leads (slots : List Value) (slot : Value) (place : Nat) : Prop := ∀ start, slot = .int start → ∃ steps, slots[cell slots.length (walk slots.length start steps)]? = some (.int place) ∧
  ∀ before, before < steps → ∃ other : Nat, other ≠ 0 ∧ slots[cell slots.length (walk slots.length start before)]? = some (.int other)
/-- A search on its way: every slot behind it held a place it passed. At a machine's word nothing is read. -/
def Walked (slots : List Value) (passed : Nat → Prop) (slot at_ : Value) : Prop := (∃ b, at_ = .bare b) ∨ ∃ start steps, slot = .int start ∧ at_ = .int (walk slots.length start steps) ∧
  ∀ before, before < steps → ∃ other : Nat, other ≠ 0 ∧ slots[cell slots.length (walk slots.length start before)]? = some (.int other) ∧ passed other
section
variable {slots : List Value} {passed : Nat → Prop} {slot at_ : Value} {n : Int} {place other : Nat}
theorem Walked.starts (whole : Integral slot) : Walked slots passed slot slot := by
  obtain ⟨n, rfl | rfl⟩ := whole
  · exact .inr ⟨n, 0, rfl, rfl, fun _ no => absurd no (by omega)⟩
  · exact .inl ⟨n, rfl⟩
theorem Walked.whole (h : Walked slots passed slot at_) : Integral at_ := by
  rcases h with ⟨b, rfl⟩ | ⟨_, _, _, rfl, _⟩
  · exact ⟨b, .inr rfl⟩
  · exact .int _
theorem Walked.next (h : Walked slots passed slot (.int n)) (there : slots[cell slots.length n]? = some (.int other)) (some_ : other ≠ 0) (good : passed other) : Walked slots passed slot (.int (bitsAnd (n + 1) (slots.length - 1))) := by
  rcases h with ⟨_, no⟩ | ⟨start, steps, is, at_is, behind⟩
  · cases no
  cases at_is
  refine .inr ⟨start, steps + 1, is, rfl, fun before within => ?_⟩
  by_cases last : before = steps
  · subst last; exact ⟨other, some_, there, good⟩
  · exact behind before (by omega)
/-- Where a search ends at an empty slot, it passed every place it could have come to. -/
theorem Walked.missed (h : Walked slots passed slot (.int n)) (empty : slots[cell slots.length n]? = some (.int 0)) (leads : Leads slots slot place) (some_ : place ≠ 0) : passed place := by
  rcases h with ⟨_, no⟩ | ⟨start, steps, is, at_is, behind⟩
  · cases no
  cases at_is
  obtain ⟨last, there, way⟩ := leads start is
  rcases Nat.lt_trichotomy last steps with less | rfl | more
  · obtain ⟨other, _, held, good⟩ := behind last less
    rw [there] at held; injection held with held; injection held with held
    exact (show place = other by omega) ▸ good
  · rw [there] at empty; injection empty with held; injection held with held; omega
  · obtain ⟨other, high, held⟩ := way steps more
    rw [empty] at held; injection held with held; injection held with held; omega
/-- A place put in an empty slot leaves every other way as it was, -/
theorem Leads.set {empty_at : Nat} {value : Value} (h : Leads slots slot place) (some_ : place ≠ 0) (empty : slots[empty_at]? = some (.int 0)) : Leads (slots.set empty_at value) slot place := by
  have apart : ∀ {at_ other : Nat}, other ≠ 0 → slots[at_]? = some (.int other) → (slots.set empty_at value)[at_]? = some (.int other) := by
    intro at_ other high there
    have : empty_at ≠ at_ := by rintro rfl; rw [empty] at there; injection there with held; injection held with held; omega
    rw [List.getElem?_set_ne this, there]
  intro start is
  obtain ⟨steps, there, way⟩ := h start is
  rw [List.length_set]
  exact ⟨steps, apart some_ there, fun before within => let ⟨other, high, held⟩ := way before within; ⟨other, high, apart high held⟩⟩
/-- and is come to from where its own search began. -/
theorem Walked.put (h : Walked slots passed slot (.int n)) (empty : slots[cell slots.length n]? = some (.int 0)) : Leads (slots.set (cell slots.length n) (.int place)) slot place := by
  rcases h with ⟨_, no⟩ | ⟨start, steps, is, at_is, behind⟩
  · cases no
  cases at_is
  intro first same
  cases is.symm.trans same
  rw [List.length_set]
  refine ⟨steps, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp empty).1], fun before within => ?_⟩
  obtain ⟨other, high, held, _⟩ := behind before within
  refine ⟨other, high, ?_⟩
  have : cell slots.length (walk slots.length start steps) ≠ cell slots.length (walk slots.length start before) := by intro same; rw [same, held] at empty; injection empty with held; injection held with held; omega
  rw [List.getElem?_set_ne this, held]
end
theorem position_fixed {at_ : Value} (whole : Integral at_) (state : State) : Calls exported (key% "position_of_index (int) -> int") [at_] state (Right fun value after => after = state ∧ ∃ n, at_ = .int n ∧ value = .int (if n < 0 then n else n + 1)) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  obtain ⟨n, rfl | rfl⟩ := whole
  · straight [↓(below _ _).calls, ↓(added _ _).calls]
    exact ⟨fun low => fun no => absurd no (by omega), fun high no => absurd no (by omega)⟩
  · straight []
    onward below_bare (gives := fun _ _ => False) _
    exact fun _ _ no => no.elim
theorem cell_is (size n : Int) : (if (if n < 0 then n else n + 1) < 0 then (if n < 0 then n else n + 1) + size else (if n < 0 then n else n + 1) - 1).toNat = cell size n := by
  unfold cell
  by_cases low : n < 0
  · simp only [if_pos low]
  · simp only [if_neg low, if_neg (show ¬ n + 1 < 0 by omega)]; congr 1; omega
theorem slot_read {address : Nat} {items : List Value} (n : Int) (state : State) (there : state.objects[address]? = some (.list items)) :
    Calls exported (key% "# (list<int>, int) -> int") [.object address, .int (if n < 0 then n else n + 1)] state (Right fun value after => after = state ∧ items[cell items.length n]? = some value) := by
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  rw [← cell_is]
  generalize (if n < 0 then n else n + 1) = at_
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  straight [↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts, item_operates there]
  exact ⟨fun low => item_right fun value inside is => ⟨rfl, by rw [ite_eq_left low]; exact is⟩, fun high => item_right fun value inside is => ⟨rfl, by rw [ite_eq_right (by omega), show (at_ - 1).toNat = at_.toNat - 1 by omega]; exact is⟩⟩
theorem slot_put {address : Nat} {items : List Value} (value : Value) (n : Int) (state : State) (there : state.objects[address]? = some (.list items)) :
    Calls exported (key% "set (int, list<int>, int) -> ø") [value, .object address, .int (if n < 0 then n else n + 1)] state (Right fun _ after => after = state.listed address (items.set (cell items.length n) value)) := by
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  rw [← cell_is]
  generalize (if n < 0 then n else n + 1) = at_
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  straight [↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts, set_operates there]
  constructor <;> (intro side; split <;> simp [noItem, called, Right, State.listed]) <;> first | rw [ite_eq_left side] | rw [ite_eq_right (by omega), show (at_ - 1).toNat = at_.toNat - 1 by omega]

section
variable {κ : Type} [Keyed κ]
/-- The first so many of these keys are come to from their slots. -/
def Reaches (keys : List κ) (slots : List Value) (count : Nat) : Prop := ∀ (place : Nat) key, place < count → keys[place]? = some key → Leads slots (Keyed.slot key slots.length) (place + 1)
theorem Reaches.more {keys : List κ} {slots more : List Value} {done : Nat} {key : κ} (h : Reaches keys slots done) (same : more.length = slots.length) (is : keys[done]? = some key) (leads : Leads more (Keyed.slot key slots.length) (done + 1))
    (others : ∀ slot other, other ≠ 0 → Leads slots slot other → Leads more slot other) : Reaches keys more (done + 1) := by
  intro place found within there
  rw [same]
  by_cases last : place = done
  · subst last; cases is.symm.trans there; exact leads
  · exact others _ _ (by omega) (h place found (by omega) there)
/-- The slots of a map with these keys: none, or the ways to each. No key is there twice. -/
def Slots (keys : List κ) (slots : List Value) : Prop := AllPlaces slots ∧ (slots = [] ∨ Reaches keys slots keys.length) ∧ keys.Nodup
theorem Slots.none : Slots ([] : List κ) [] := ⟨by nofun, .inl rfl, .nil⟩
end

/-! ### A map -/

variable {κ : Type} [Keyed κ]

/-- Among these objects the value is a map whose keys are these and whose values are these, with slots of which this is said. -/
def MapHeld (kind : String) (objects : List Object) (keys : List κ) (values : List Value) (map : Nat) (places : Nat × Nat × Nat) (said : List Value → Prop) : Prop :=
  objects[map]? = some (.record kind [("keys", .object places.1), ("values", .object places.2.1), ("slots", .object places.2.2)]) ∧
  objects[places.1]? = some (.list (keys.map Keyed.held)) ∧ objects[places.2.1]? = some (.list values) ∧ (∃ slots, said slots ∧ objects[places.2.2]? = some (.list slots)) ∧
  places.1 ≠ places.2.1 ∧ places.1 ≠ places.2.2 ∧ places.2.1 ≠ places.2.2 ∧ keys.length = values.length
/-- A map in which every key is found. -/
def MapOf (kind : String) (objects : List Object) (keys : List κ) (values : List Value) (map : Nat) (places : Nat × Nat × Nat) : Prop := MapHeld kind objects keys values map places (Slots keys)

/-- A key's place, counted from 1, or 0 when it has none. -/
def Placed (keys : List κ) (key : κ) (value : Value) : Prop := ∃ at_ : Int, value = .int at_ ∧ (at_ ≠ 0 → 0 < at_ ∧ keys[(at_ - 1).toNat]? = some key) ∧ (at_ = 0 → key ∉ keys)
/-- What the maps' rules ask of one type of key: its name in wax, the constructor of its values, the comparison of two and the slot of one. -/
def keyRules (key : String) : Lean.MacroM (Lean.Ident × Lean.Ident × Lean.Ident × Lean.Ident) :=
  let named (a b c d : Lean.Name) := pure (Lean.mkIdent a, Lean.mkIdent b, Lean.mkIdent c, Lean.mkIdent d)
  match key with
  | "int" => named ``Int ``Value.int ``same_ints ``int_slot_fixed
  | "text" => named ``String ``Value.text ``same_texts ``text_slot_fixed
  | _ => Lean.Macro.throwUnsupported
/-- The rules for keys of this type: `int_slotted`, `_index`, `_taken`. -/
syntax "key_words " str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(key_words $key) => do
    let k := key.getString
    let (type, held, same_keys, slot) ← keyRules k
    let named (part : String) := mkIdent (.mkSimple (k ++ part))
    let listing (part : String) := mkIdent (.mkSimple (k ++ "_list" ++ part))
    let slotted_key := Syntax.mkStrLit s!"key_slotted (list<int>, list<{k}>, int) -> ø"
    let index_key := Syntax.mkStrLit s!"index_of (list<{k}>, {k}) -> position"
    `(theorem $(named "_slotted") (depth : Nat) {slots keys place : Nat} {taken : List Value} {all_keys : List $type} {key : $type} (state : State) (there : state.objects[slots]? = some (.list taken)) (keys_there : state.objects[keys]? = some (.list (all_keys.map $held)))
          (all : AllPlaces taken) (key_is : all_keys[place]? = some key) :
          Calls (checking depth) (key% $slotted_key) [.object slots, .object keys, .int ((place + 1 : Nat) : Int)] state (Right fun _ after => ∃ more, AllPlaces more ∧ more.length = taken.length ∧ Leads more (Keyed.slot key taken.length) (place + 1) ∧
            (∀ slot other, other ≠ 0 → Leads taken slot other → Leads more slot other) ∧ after = state.listed slots more) := by
        refine Calls.right (function := function% $slotted_key) (by known) (by known) (by rfl) fun depth _ => ?_
        straight []
        onward $(listing "_item") _ _ (by exact keys_there)
        rintro found after ⟨rfl, -, item⟩
        have item := item (by omega)
        rw [show (((place : Int) + 1) - 1).toNat = place by omega, List.getElem?_map, key_is] at item
        obtain rfl : $held key = found := by simpa using item
        have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
        straight [↓counts]
        onward ($slot key taken.length).choose_spec.2 _
        rintro _ after ⟨rfl, rfl⟩
        straight []
        refine Meets.turns (fun now => (∃ at_, now.read (variable% "at" ∈ $slotted_key) = some at_ ∧ Walked taken (fun _ => True) (Keyed.slot key taken.length) at_) ∧ now.read (variable% "slots" ∈ $slotted_key) = some (.object slots) ∧ now.read (variable% "place" ∈ $slotted_key) = some (.int ((place : Int) + 1)) ∧
          now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ _ ?_
        · rintro ⟨locals, _, _, _⟩ ⟨⟨at_, at_is, walked⟩, slots_is, place_is, rfl, rfl, rfl⟩
          turning [at_is, slots_is]
          onward position_fixed walked.whole _
          rintro _ after ⟨rfl, n, rfl, rfl⟩
          turning []
          onward slot_read n _ (by exact there)
          rintro found after ⟨rfl, item⟩
          obtain ⟨found, rfl⟩ := all _ (List.mem_of_getElem? item)
          turning [↓(differ _ _).calls, at_is, slots_is, place_is, ↓counts, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓(anded _ _).calls]
          refine ⟨fun some_ => walked.next item some_ trivial, fun empty => ?_⟩
          subst empty
          onward position_fixed (.int n) _
          rintro _ after ⟨rfl, _, same, rfl⟩
          cases same
          turning []
          onward slot_put _ n _ (by exact there)
          rintro _ after rfl
          turning []
          exact ⟨_, all.set _ (place + 1), by simp, walked.put (place := place + 1) item, fun _ _ some_ leads => leads.set some_ item, rfl⟩
        · exact ⟨⟨Keyed.slot key taken.length, by reads; rfl, .starts ($slot key taken.length).choose_spec.1⟩, by reads, by reads, rfl, rfl, rfl⟩
      theorem $(named "_index") {keys : List $type} {address : Nat} (key : $type) (state : State) (there : state.objects[address]? = some (.list (keys.map $held))) :
          Calls exported (key% $index_key) [.object address, $held key] state (Right fun value after => after = state ∧ Placed keys key value) := by
        have counts := fun locals post => $(listing "_count") (State.mk locals state.globals state.objects state.world) there post
        refine Calls.plainly (function := _) (by known) (by rfl) ?_
        straight [↓counts, ↓(subtracted _ _).calls, ↓(added _ _).calls]
        refine Meets.each (fun done now => now.read (variable% "xs" ∈ $index_key) = some (.object address) ∧ now.read (variable% "item" ∈ $index_key) = some ($held key) ∧ now.read (variable% "first·" ∈ $index_key) = some (.int 1) ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ∧ ∀ before : Nat, before < done → keys[before]? ≠ some key)
          keys.length rfl ?_ ⟨by reads, by reads, by reads, rfl, rfl, rfl, fun _ no => absurd no (by omega)⟩ ?_
        · rintro done ⟨locals, _, _, _⟩ within ⟨xs_is, item_is, first_is, rfl, rfl, rfl, behind⟩
          turning [xs_is, item_is, first_is, ↓(subtracted _ _).calls, ↓(added _ _).calls]
          onward $(listing "_item") _ _ (by exact there)
          rintro found after ⟨rfl, -, item⟩
          have item := item (by omega)
          rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega, List.getElem?_map, List.getElem?_eq_getElem within] at item
          obtain rfl : $held keys[done] = found := by simpa using item
          turning [item_is, xs_is, first_is, ↓($same_keys _ _).calls]
          refine ⟨fun same => ⟨_, rfl, fun _ => ⟨by omega, ?_⟩, fun no => absurd no (by omega)⟩, fun other => ?_⟩
          · rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega, List.getElem?_eq_getElem within, same]
          · refine ⟨fun before less => ?_, by simp [limitOf]⟩
            by_cases last : before = done
            · subst last; rw [List.getElem?_eq_getElem within]; exact fun is => other (Option.some.inj is)
            · exact behind before (by omega)
        · rintro ⟨locals, _, _, _⟩ ⟨xs_is, item_is, first_is, rfl, rfl, rfl, behind⟩
          turning []
          exact ⟨0, rfl, by simp, fun _ among => let ⟨place, within, is⟩ := List.mem_iff_getElem.mp among; behind place within (by rw [List.getElem?_eq_getElem within, is])⟩
      theorem $(named "_taken") {keys : List $type} {place : Int} {found : Value} (item : Item (keys.map $held) place found) : ∃ key, found = $held key ∧ (0 < place → keys[(place - 1).toNat]? = some key) := by
        obtain ⟨is, at_⟩ := item
        obtain ⟨key, -, rfl⟩ := List.mem_map.mp is
        exact ⟨key, rfl, fun high => by simpa using at_ high⟩)
key_words "int"
key_words "text"

theorem empty_is {address : Nat} {items : List Value} (state : State) (there : state.objects[address]? = some (.list items)) (post : Post) : Calls exported (key% "empty (list<int>) -> bool") [.object address] state post ↔ post (.value (.truth items.isEmpty)) state := by
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  straight [↓counts, ↓(same_ints _ _).calls]
  cases items <;> rfl
theorem AllPlaces.dropLast {items : List Value} (h : AllPlaces items) : AllPlaces items.dropLast := fun _ is => h _ (List.dropLast_subset _ is)
theorem AllPlaces.more {items : List Value} (h : AllPlaces items) (n : Nat) : AllPlaces (items ++ [.int n]) := by
  intro item is; rcases List.mem_append.mp is with is | is
  · exact h _ is
  · exact ⟨n, by simpa using is⟩
theorem wanted_is (count : Nat) (state : State) : Calls exported (key% "slots_wanted (int) -> int") [.int count] state (Right fun value after => after = state ∧ ∃ size : Int, value = .int size) := by
  have from_ : Gives exported (key% "INDEXED_FROM () -> int") [] (.int 8) := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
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
def Reslotting (named : String × String × String) (state : State) (places : Nat × Nat × Nat) (size : Int) (said : List Value → Prop) (now : State) : Prop :=
  (now.read named.1 = some (.object places.2.2) ∧ now.read named.2.1 = some (.object places.1) ∧ now.read named.2.2 = some (.int size) ∧ now.globals = state.globals ∧ now.world = state.world) ∧
    ∃ more, AllPlaces more ∧ said more ∧ now.objects = state.objects.set places.2.2 (.list more)
theorem Reslotting.there (state : State) {ints : List Value} (more : List Value) {places : Nat × Nat × Nat} (inside : places.2.2 < state.objects.length) (apart : places.1 ≠ places.2.2) (keys_there : state.objects[places.1]? = some (.list ints)) :
    (state.objects.set places.2.2 (.list more))[places.2.2]? = some (.list more) ∧ (state.objects.set places.2.2 (.list more))[places.1]? = some (.list ints) ∧
    (∀ now post, now.objects = state.objects.set places.2.2 (.list more) → (Calls exported (key% "# (list<int>) -> int") [.object places.2.2] now post ↔ post (.value (.int more.length)) now)) := by
  have there : (state.objects.set places.2.2 (.list more))[places.2.2]? = some (.list more) := by simp [inside]
  have keyed_there : (state.objects.set places.2.2 (.list more))[places.1]? = some (.list ints) := by simp [apart.symm, keys_there]
  exact ⟨there, keyed_there, fun now post same => int_list_count now (by rw [same]; exact there) post⟩

/-- These keys and values are the ones before, but that this key has this value. -/
structure Entered (keys : List κ) (values : List Value) (key : κ) (value : Value) (keys' : List κ) (values' : List Value) : Prop where
  either : ∀ (place : Nat) k v, keys'[place]? = some k → values'[place]? = some v → (keys[place]? = some k ∧ values[place]? = some v) ∨ (k = key ∧ v = value)
  among : ∀ k, k ∈ keys ∨ k = key → k ∈ keys'
  now : ∃ place : Nat, keys'[place]? = some key ∧ values'[place]? = some value
instance {keys : List κ} {values : List Value} {key : κ} {value : Value} {keys' : List κ} {values' : List Value} : CoeFun (Entered keys values key value keys' values') fun _ =>
    ∀ (place : Nat) k v, keys'[place]? = some k → values'[place]? = some v → (keys[place]? = some k ∧ values[place]? = some v) ∨ (k = key ∧ v = value) := ⟨Entered.either⟩
theorem Entered.added {keys : List κ} {values : List Value} {key : κ} {value : Value} (one : keys.length = values.length) : Entered keys values key value (keys ++ [key]) (values ++ [value]) := by
  refine ⟨?_, fun k is => by simpa using is, keys.length, by simp, by rw [one]; simp⟩
  intro place k v at_ gives
  rcases Nat.lt_trichotomy place keys.length with less | rfl | more
  · rw [List.getElem?_append_left less] at at_; rw [List.getElem?_append_left (one ▸ less)] at gives; exact .inl ⟨at_, gives⟩
  · rw [one] at gives; simp at at_ gives; exact .inr ⟨at_.symm, gives.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_
theorem Entered.replaced {keys : List κ} {values : List Value} {key : κ} {value : Value} {at_ : Nat} (is : keys[at_]? = some key) (one : keys.length = values.length) : Entered keys values key value keys (values.set at_ value) := by
  refine ⟨?_, fun k among => among.elim _root_.id fun same => same ▸ List.mem_of_getElem? is, at_, is, List.getElem?_set_self (one ▸ (List.getElem?_eq_some_iff.mp is).1)⟩
  intro place k v there gives
  by_cases same : at_ = place
  · subst same; rw [is] at there; cases there
    rw [List.getElem?_set_self'] at gives
    cases old : values[at_]? <;> simp [old] at gives
    exact .inr ⟨rfl, gives.symm⟩
  · rw [List.getElem?_set_ne same] at gives; exact .inl ⟨there, gives⟩

section
variable {kind : String} {objects : List Object} {keys : List κ} {values : List Value} {map : Nat} {places : Nat × Nat × Nat}
theorem MapHeld.apart {said : List Value → Prop} (is : MapHeld kind objects keys values map places said) : map ≠ places.1 ∧ map ≠ places.2.1 ∧ map ≠ places.2.2 := by
  obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, -⟩ := is
  refine ⟨?_, ?_, ?_⟩ <;> intro same <;> rw [same] at map_there <;> simp_all
theorem MapHeld.added {said said' : List Value → Prop} (is : MapHeld kind objects keys values map places said) (value : Value) (key : κ) (still : ∀ slots, said slots → said' slots) :
    MapHeld kind ((objects.set places.1 (.list (keys.map Keyed.held ++ [Keyed.held key]))).set places.2.1 (.list (values ++ [value]))) (keys ++ [key]) (values ++ [value]) map places said' := by
  obtain ⟨a, b, c⟩ := is.apart
  obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, one, two, three, length⟩ := is
  have inside := (List.getElem?_eq_some_iff.mp keys_there).1
  have inside' := (List.getElem?_eq_some_iff.mp values_there).1
  exact ⟨by simp [a.symm, b.symm, map_there], by simp [one.symm, inside], by simp [inside'], ⟨slots, still _ all, by simp [two, three, slots_there]⟩, one, two, three, by simp [length]⟩
theorem MapHeld.slotted {said said' : List Value → Prop} (is : MapHeld kind objects keys values map places said) {more : List Value} (all : said' more) : MapHeld kind (objects.set places.2.2 (.list more)) keys values map places said' := by
  obtain ⟨a, b, c⟩ := is.apart
  obtain ⟨map_there, keys_there, values_there, ⟨slots, _, slots_there⟩, one, two, three, length⟩ := is
  have inside := (List.getElem?_eq_some_iff.mp slots_there).1
  exact ⟨by simp [c.symm, map_there], by simp [two.symm, keys_there], by simp [three.symm, values_there], ⟨more, all, by simp [inside]⟩, one, two, three, length⟩
theorem MapOf.replaced (is : MapOf kind objects keys values map places) (value : Value) (place : Nat) : MapOf kind (objects.set places.2.1 (.list (values.set place value))) keys (values.set place value) map places := by
  obtain ⟨a, b, c⟩ := MapHeld.apart is
  obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, one, two, three, length⟩ := is
  have inside := (List.getElem?_eq_some_iff.mp values_there).1
  exact ⟨by simp [b.symm, map_there], by simp [one.symm, keys_there], by simp [inside], ⟨slots, all, by simp [three, slots_there]⟩, one, two, three, by simp [length]⟩
end

/-- The map gives this value for this key. -/
def Holds (keys : List κ) (values : List Value) (key : κ) (value : Value) : Prop := ∃ place : Nat, keys[place]? = some key ∧ values[place]? = some value
/-- The rules for maps to values of this type: `terms_held_keys`, `_held_values`, `_held_slots`, `_place`, `_reslotted`, `_set`. -/
syntax "map_words " ident ident str str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(map_words $name $list $key $value) => do
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    let listing (part : String) := mkIdentFrom list (list.getId.appendAfter part)
    let (k, v) := (key.getString, value.getString)
    let (type, held, same_keys, slot) ← keyRules k
    let keying (part : String) := mkIdent (.mkSimple (k ++ part))
    let kind := Syntax.mkStrLit s!"map<{k}, {v}>"
    let keys_key := Syntax.mkStrLit s!"held_keys (map<{k}, {v}>) -> list<{k}>"
    let values_key := Syntax.mkStrLit s!"held_values (map<{k}, {v}>) -> list<{v}>"
    let slots_key := Syntax.mkStrLit s!"held_slots (map<{k}, {v}>) -> list<int>"
    let place_key := Syntax.mkStrLit s!"key_place (map<{k}, {v}>, {k}) -> int"
    let reslotted_key := Syntax.mkStrLit s!"reslotted (map<{k}, {v}>, bool) -> ø"
    let key_count := Syntax.mkStrLit s!"# (list<{k}>) -> int"
    let set_key := Syntax.mkStrLit s!"set ({v}, map<{k}, {v}>, {k}) -> ø"
    `(theorem $(named "_held_keys") {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} {said : List Value → Prop} (state : State) (is : MapHeld $kind state.objects keys values map places said) (post : Post) : Calls exported (key% $keys_key) [.object map] state post ↔ post (.value (.object places.1)) state := by
        refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
        body_does [State.part, Object.fields, is.1]
      theorem $(named "_held_values") {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} {said : List Value → Prop} (state : State) (is : MapHeld $kind state.objects keys values map places said) (post : Post) : Calls exported (key% $values_key) [.object map] state post ↔ post (.value (.object places.2.1)) state := by
        refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
        body_does [State.part, Object.fields, is.1]
      theorem $(named "_held_slots") {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} {said : List Value → Prop} (state : State) (is : MapHeld $kind state.objects keys values map places said) (post : Post) : Calls exported (key% $slots_key) [.object map] state post ↔ post (.value (.object places.2.2)) state := by
        refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
        body_does [State.part, Object.fields, is.1]
      theorem $(named "_place") (depth : Nat) {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : $type) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $place_key) [.object map, $held key] state
            (Right fun value after => after = state ∧ Placed keys key value) := by
        obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, -⟩ := id is
        refine Calls.right (function := function% $place_key) (by known) (by known) (by rfl) fun depth _ => ?_
        have keys_is := fun locals post => $(named "_held_keys") (State.mk locals state.globals state.objects state.world) is post
        have slots_is := fun locals post => $(named "_held_slots") (State.mk locals state.globals state.objects state.world) is post
        have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) slots_there post
        have empty := fun locals post => empty_is (State.mk locals state.globals state.objects state.world) slots_there post
        straight [↓keys_is, ↓slots_is, ↓counts, ↓empty]
        refine ⟨fun _ => ?_, fun some_ => ?_⟩
        · onward $(keying "_index") key _ (by exact keys_there)
          rintro value after ⟨rfl, is⟩
          straight []
          exact is
        have ways := all.2.1.resolve_left (by simpa using some_)
        onward ($slot key slots.length).choose_spec.2 _
        rintro _ after ⟨rfl, rfl⟩
        have whole := ($slot key slots.length).choose_spec.1
        straight []
        onward position_fixed whole _
        rintro _ after ⟨rfl, n, start_is, rfl⟩
        straight []
        onward slot_read n _ (by exact slots_there)
        rintro found after ⟨rfl, item⟩
        obtain ⟨found, rfl⟩ := all.1 _ (List.mem_of_getElem? item)
        straight []
        refine Meets.turns (fun now => (∃ (n : Int) (place : Nat), now.read (variable% "at" ∈ $place_key) = some (.int n) ∧ now.read (variable% "place" ∈ $place_key) = some (.int place) ∧ slots[cell slots.length n]? = some (.int place) ∧ Walked slots (fun place => keys[place - 1]? ≠ some key) (Keyed.slot key slots.length) (.int n)) ∧
          now.read (variable% "slots" ∈ $place_key) = some (.object places.2.2) ∧ now.read (variable% "keys" ∈ $place_key) = some (.object places.1) ∧ now.read (variable% "key" ∈ $place_key) = some ($held key) ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ _ ?_
        · rintro ⟨locals, _, _, _⟩ ⟨⟨n, place, at_is, place_is, item, walked⟩, slots_is, keys_is, key_is, rfl, rfl, rfl⟩
          turning [at_is, place_is, slots_is, keys_is, key_is, ↓(differ _ _).calls]
          refine ⟨fun some_ => ?_, fun empty => ?_⟩
          · onward $(keying "_list_item") _ _ (by exact keys_there)
            rintro found after ⟨rfl, key_item⟩
            obtain ⟨found, rfl, there⟩ := $(keying "_taken") key_item
            have there := there (by omega)
            turning [at_is, place_is, slots_is, keys_is, key_is, ↓($same_keys _ _).calls, ↓counts, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓(anded _ _).calls]
            refine ⟨fun same => ⟨_, rfl, fun _ => ⟨by omega, same ▸ there⟩, fun no => absurd no (by omega)⟩, fun other => ?_⟩
            have walked := walked.next item some_ (by rw [show place - 1 = ((place : Int) - 1).toNat by omega, there]; exact fun is => other (Option.some.inj is))
            onward position_fixed (.int _) _
            rintro _ after ⟨rfl, _, same, rfl⟩
            cases same
            turning [slots_is]
            onward slot_read _ _ (by exact slots_there)
            rintro found after ⟨rfl, item⟩
            obtain ⟨found, rfl⟩ := all.1 _ (List.mem_of_getElem? item)
            turning [slots_is, keys_is, key_is]
            exact ⟨found, rfl, item, walked⟩
          · subst empty
            refine ⟨0, rfl, by simp, fun _ among => ?_⟩
            obtain ⟨place, within, is⟩ := List.mem_iff_getElem.mp among
            have is : keys[place]? = some key := by rw [List.getElem?_eq_getElem within, is]
            exact walked.missed item (ways place key within is) (by omega) is
        · exact ⟨⟨n, found, by reads [start_is], by reads, item, start_is ▸ .starts whole⟩, by reads, by reads, by reads, rfl, rfl, rfl⟩
      abbrev $(named "_reslotting") : String × String × String := (variable% "slots" ∈ $reslotted_key, variable% "keys" ∈ $reslotted_key, variable% "size" ∈ $reslotted_key)
      theorem $(named "_reslotted") (depth : Nat) {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (one_more : Bool) (state : State) (is : MapHeld $kind state.objects keys values map places fun slots => AllPlaces slots ∧ (one_more = true → 0 < keys.length ∧ (slots = [] ∨ Reaches keys slots (keys.length - 1)))) :
          Calls (checking depth) (key% $reslotted_key) [.object map, .truth one_more] state (Right fun _ after => ∃ more, AllPlaces more ∧ (more = [] ∨ Reaches keys more keys.length) ∧ after = state.listed places.2.2 more) := by
        obtain ⟨map_there, keys_there, values_there, ⟨slots, ⟨all, nearly⟩, slots_there⟩, -, apart, -⟩ := id is
        have inside : places.2.2 < state.objects.length := (List.getElem?_eq_some_iff.mp slots_there).1
        refine Calls.right (function := function% $reslotted_key) (by known) (by known) (by rfl) fun depth _ => ?_
        have keys_is := fun locals post => $(named "_held_keys") (State.mk locals state.globals state.objects state.world) is post
        have slots_is := fun locals post => $(named "_held_slots") (State.mk locals state.globals state.objects state.world) is post
        have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) slots_there post
        have key_counts := fun locals post => $(keying "_list_count") (State.mk locals state.globals state.objects state.world) keys_there post
        straight [↓keys_is, ↓slots_is, ↓key_counts]
        onward wanted_is _ _
        rintro _ after ⟨rfl, size, rfl⟩
        straight [↓counts, ↓(above _ _).calls, ↓(same_ints _ _).calls]
        refine ⟨fun more_ => ⟨fun high => ⟨fun full => ?_, fun _ => ?_⟩, fun _ => ?_⟩, fun _ => ?_⟩
        · have key_counts := fun locals => key_counts locals
          straight [↓key_counts]
          obtain ⟨count, nearly⟩ := nearly more_
          have nearly := nearly.resolve_left (by rintro rfl; simp at full; omega)
          have last_is := List.getElem?_eq_getElem (l := keys) (i := keys.length - 1) (by omega)
          rw [show (keys.length : Int) = ((keys.length - 1 + 1 : Nat) : Int) by omega]
          onward $(keying "_slotted") _ _ (by exact slots_there) (by exact keys_there) all last_is
          rintro _ after ⟨more, all, long, leads, others, rfl⟩
          straight []
          exact ⟨more, all, .inr ((show keys.length - 1 + 1 = keys.length by omega) ▸ nearly.more long last_is leads others), rfl⟩
        all_goals
          refine Meets.turns (Reslotting ($(named "_reslotting")) state places size fun _ => True) ?_ _ ⟨⟨by reads, by reads, by reads, rfl, rfl⟩, slots, all, trivial, (set_there slots_there).symm⟩
          rintro ⟨locals, _, _, _⟩ ⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, -, rfl⟩
          obtain ⟨there, keyed_there, counts⟩ := Reslotting.there state more inside apart keys_there
          have key_counts : ∀ now post, now.objects = state.objects.set places.2.2 (.list more) → (Calls exported (key% $key_count) [.object places.1] now post ↔ post (.value (.int (keys.map $held).length)) now) := fun now post same => $(keying "_list_count") now (by rw [same]; exact keyed_there) post
          turning [slots_is, size_is, ↓counts, ↓(above _ _).calls]
          refine ⟨fun _ => ?_, fun few => ?_⟩
          · onward int_list_pop _ (by exact there)
            rintro _ after rfl
            turning []
            exact ⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, _, all.dropLast, trivial, by simp [State.listed]⟩
          turning [slots_is, size_is, ↓counts, ↓(subtracted _ _).calls, ↓(added _ _).calls]
          refine Meets.times (fun _ now => Reslotting ($(named "_reslotting")) state places size (fun more => (more.length : Int) ≤ size) now ∧ now.read (variable% "first·" 1 ∈ $reslotted_key) = some (.int 0)) more.length ?_ ?_ ?_ ?_
          · omega
          · clear all there keyed_there counts key_counts slots_is keys_is size_is
            rintro done ⟨locals, _, _, _⟩ _ ⟨⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, few, rfl⟩, first_is⟩
            obtain ⟨there, keyed_there, counts⟩ := Reslotting.there state more inside apart keys_there
            have key_counts : ∀ now post, now.objects = state.objects.set places.2.2 (.list more) → (Calls exported (key% $key_count) [.object places.1] now post ↔ post (.value (.int (keys.map $held).length)) now) := fun now post same => $(keying "_list_count") now (by rw [same]; exact keyed_there) post
            turning [slots_is, first_is, ↓(subtracted _ _).calls, ↓(added _ _).calls]
            onward position_fixed (.int _) _
            rintro _ after ⟨rfl, _, same, rfl⟩
            cases same
            turning [slots_is]
            onward int_list_set _ _ _ (by exact there)
            rintro _ after ⟨place, -, rfl⟩
            turning []
            exact ⟨⟨⟨⟨by reads [read_listed, slots_is], by reads [read_listed, keys_is], by reads [read_listed, size_is], rfl, rfl⟩, _, all.set place 0, by simpa using few, by simp [State.listed, write_objects]⟩, by reads [read_listed, first_is]⟩, by reads [read_listed], by reads [read_listed]⟩
          · exact ⟨⟨⟨by reads [slots_is], by reads [keys_is], by reads [size_is], rfl, rfl⟩, more, all, by omega, rfl⟩, by reads⟩
          clear all there keyed_there counts key_counts slots_is keys_is size_is few
          rintro ⟨locals, _, _, _⟩ ⟨⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, few, rfl⟩, -⟩
          turning [slots_is]
          refine Meets.turns (Reslotting ($(named "_reslotting")) state places size fun more => (more.length : Int) ≤ size) ?_ _ ⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, few, rfl⟩
          clear all slots_is keys_is size_is few
          rintro ⟨locals, _, _, _⟩ ⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, few, rfl⟩
          obtain ⟨there, keyed_there, counts⟩ := Reslotting.there state more inside apart keys_there
          have key_counts : ∀ now post, now.objects = state.objects.set places.2.2 (.list more) → (Calls exported (key% $key_count) [.object places.1] now post ↔ post (.value (.int (keys.map $held).length)) now) := fun now post same => $(keying "_list_count") now (by rw [same]; exact keyed_there) post
          turning [slots_is, size_is, ↓counts, ↓(below _ _).calls]
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · onward int_list_add _ _ (by exact there)
            rintro _ after rfl
            turning []
            exact ⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, _, all.more 0, by simp; omega, by simp [State.listed]⟩
          turning [keys_is, size_is, ↓key_counts, ↓(above _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls]
          refine ⟨fun _ => ?_, fun none_ => ?_⟩
          · refine Meets.times (fun done now => Reslotting ($(named "_reslotting")) state places size (fun more => Reaches keys more done) now ∧ now.read (variable% "first·" 2 ∈ $reslotted_key) = some (.int 1)) keys.length ?_ ?_ ?_ ?_
            · rfl
            · clear all there keyed_there counts key_counts slots_is keys_is size_is few
              rintro done ⟨locals, _, _, _⟩ within ⟨⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, reaches, rfl⟩, first_is⟩
              obtain ⟨there, keyed_there, counts⟩ := Reslotting.there state more inside apart keys_there
              have key_counts : ∀ now post, now.objects = state.objects.set places.2.2 (.list more) → (Calls exported (key% $key_count) [.object places.1] now post ↔ post (.value (.int (keys.map $held).length)) now) := fun now post same => $(keying "_list_count") now (by rw [same]; exact keyed_there) post
              turning [slots_is, keys_is, first_is, ↓(subtracted _ _).calls, ↓(added _ _).calls]
              rw [show 1 + ((done : Int) + 1) - 1 = ((done + 1 : Nat) : Int) by omega]
              onward $(keying "_slotted") _ _ (by exact there) (by exact keyed_there) all (List.getElem?_eq_getElem within)
              rintro _ after ⟨more, all, long, leads, others, rfl⟩
              turning []
              exact ⟨⟨⟨⟨by reads [read_listed, slots_is], by reads [read_listed, keys_is], by reads [read_listed, size_is], rfl, rfl⟩, _, all, reaches.more long (List.getElem?_eq_getElem within) leads others, by simp [State.listed, write_objects]⟩, by reads [read_listed, first_is]⟩, by reads [read_listed], by reads [read_listed]⟩
            · exact ⟨⟨⟨by reads [slots_is], by reads [keys_is], by reads [size_is], rfl, rfl⟩, more, all, fun _ _ no => absurd no (by omega), rfl⟩, by reads⟩
            clear all there keyed_there counts key_counts slots_is keys_is size_is few
            rintro ⟨locals, _, _, _⟩ ⟨⟨⟨slots_is, keys_is, size_is, rfl, rfl⟩, more, all, reaches, rfl⟩, -⟩
            turning []
            exact ⟨more, all, .inr reaches, rfl⟩
          · exact ⟨more, all, .inl (List.length_eq_zero_iff.mp (by omega)), rfl⟩
      theorem $(named "_set") (depth : Nat) {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (value : Value) (key : $type) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $set_key) [value, .object map, $held key] state
            (Right fun _ after => Elsewhere state after [places.1, places.2.1, places.2.2] ∧ ∃ keys' values', MapOf $kind after.objects keys' values' map places ∧ Entered keys values key value keys' values') := by
        obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, one, two, three, length⟩ := id is
        refine Calls.right (function := function% $set_key) (by known) (by known) (by rfl) fun depth _ => ?_
        have keys_is := fun locals post => $(named "_held_keys") (State.mk locals state.globals state.objects state.world) is post
        have values_is := fun locals post => $(named "_held_values") (State.mk locals state.globals state.objects state.world) is post
        straight []
        onward $(named "_place") _ _ _ is
        rintro _ after ⟨rfl, at_, rfl, found, absent⟩
        straight [↓values_is, ↓keys_is, ↓(same_ints _ _).calls]
        refine ⟨fun nowhere => ?_, fun some_ => ?_⟩
        · onward $(keying "_list_add") _ _ (by exact keys_there)
          rintro _ after rfl
          straight []
          straight [State.listed]
          have values_still : (state.objects.set places.1 (.list (keys.map $held ++ [$held key])))[places.2.1]? = some (.list values) := by simp [one, values_there]
          onward $(listing "_add") _ _ (by exact values_still)
          rintro _ after rfl
          straight [State.listed]
          have after_ : MapHeld $kind ((state.objects.set places.1 (.list (keys.map $held ++ [$held key]))).set places.2.1 (.list (values ++ [value]))) (keys ++ [key]) (values ++ [value]) map places fun slots => AllPlaces slots ∧ (true = true → 0 < (keys ++ [key]).length ∧ (slots = [] ∨ Reaches (keys ++ [key]) slots ((keys ++ [key]).length - 1))) :=
            is.added value key fun slots ⟨all, ways, _⟩ => ⟨all, fun _ => ⟨by simp, ways.imp_right fun ways place found within there => ways place found (by simpa using within) (by rwa [List.getElem?_append_left (by simpa using within)] at there)⟩⟩
          onward $(named "_reslotted") _ true _ (by exact after_)
          rintro _ after ⟨more, all', ways, rfl⟩
          have single : (keys ++ [key]).Nodup := List.nodup_append.mpr ⟨all.2.2, by simp, by intro a one b two; simp at two; subst two; rintro rfl; exact absent nowhere one⟩
          straight [State.listed]
          refine ⟨⟨rfl, rfl, rfl, by simp, fun other apart => ?_⟩, _, _, after_.slotted ⟨all', ways, single⟩, .added length⟩
          simp at apart
          simp [Ne.symm apart.1, Ne.symm apart.2.1, Ne.symm apart.2.2]
        · obtain ⟨high, found⟩ := found some_
          straight [↓(subtracted _ _).calls, ↓(position (at_ - 1) (by omega)).calls]
          onward $(listing "_set") _ _ _ (by exact values_there)
          rintro _ after ⟨place, where_, rfl⟩
          straight [State.listed]
          obtain rfl := where_ (by omega)
          refine ⟨⟨rfl, rfl, rfl, by simp, fun other apart => ?_⟩, _, _, is.replaced _ _, .replaced found length⟩
          simp at apart
          simp [Ne.symm apart.2.1])
/-- The value of a key that is there. -/
syntax "map_taken " ident ident str str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(map_taken $name $list $key $value) => do
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    let listing (part : String) := mkIdentFrom list (list.getId.appendAfter part)
    let (k, v) := (key.getString, value.getString)
    let (type, held, _, _) ← keyRules k
    let keying (part : String) := mkIdent (.mkSimple (k ++ part))
    let kind := Syntax.mkStrLit s!"map<{k}, {v}>"
    let taken_key := Syntax.mkStrLit s!"# (map<{k}, {v}>, {k}) -> {v}"
    `(theorem $(named "_taken") (depth : Nat) {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : $type) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $taken_key) [.object map, $held key] state (Right fun value after => after = state ∧ Holds keys values key value) := by
        have values_is := fun locals post => $(named "_held_values") (State.mk locals state.globals state.objects state.world) is post
        refine Calls.right (function := function% $taken_key) (by known) (by known) (by rfl) fun depth _ => ?_
        straight []
        onward $(named "_place") _ _ _ is
        rintro _ after ⟨rfl, at_, rfl, found, -⟩
        straight [↓values_is, ↓(same_ints _ _).calls]
        refine ⟨fun _ => ⟨raises_never (by rfl), by easily⟩, fun some_ => ?_⟩
        obtain ⟨high, found⟩ := found some_
        onward $(listing "_item") _ _ (by exact is.2.2.1)
        rintro value after ⟨rfl, -, there⟩
        straight []
        exact ⟨_, found, there high⟩)
/-- What a map gives for a key: what it holds for it, or nothing where it has no such key. -/
def Got (keys : List κ) (values : List Value) (name : κ) (value : Value) : Prop := value = .nothing ∧ name ∉ keys ∨ Holds keys values name value
theorem Got.one {keys : List κ} {values : List Value} {name : κ} {one other : Value} (single : keys.Nodup) (h : Got keys values name one) (g : Got keys values name other) : one = other := by
  rcases h with ⟨rfl, none_⟩ | ⟨place, is, there⟩ <;> rcases g with ⟨rfl, none_'⟩ | ⟨place', is', there'⟩
  · rfl
  · exact absurd (List.mem_of_getElem? is') none_
  · exact absurd (List.mem_of_getElem? is) none_'
  · obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp is
    obtain ⟨low', is'⟩ := List.getElem?_eq_some_iff.mp is'
    obtain rfl := (List.getElem_inj single).mp (is.trans is'.symm)
    exact Option.some.inj (there.symm.trans there')
/-- The value of a key, or nothing. -/
syntax "map_get " ident ident str str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(map_get $name $list $key $value) => do
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    let listing (part : String) := mkIdentFrom list (list.getId.appendAfter part)
    let (k, v) := (key.getString, value.getString)
    let (type, held, _, _) ← keyRules k
    let keying (part : String) := mkIdent (.mkSimple (k ++ part))
    let kind := Syntax.mkStrLit s!"map<{k}, {v}>"
    let get_key := Syntax.mkStrLit s!"get (map<{k}, {v}>, {k}) -> {v}?"
    `(theorem $(named "_got") (depth : Nat) {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : $type) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $get_key) [.object map, $held key] state (Right fun value after => after = state ∧ Got keys values key value) := by
        have values_is := fun locals post => $(named "_held_values") (State.mk locals state.globals state.objects state.world) is post
        refine Calls.right (function := function% $get_key) (by known) (by known) (by rfl) fun depth _ => ?_
        straight []
        onward $(named "_place") _ _ _ is
        rintro _ after ⟨rfl, at_, rfl, found, missing⟩
        straight [↓values_is, ↓(above _ _).calls]
        refine ⟨fun high => ?_, fun low => .inl ⟨rfl, missing (by omega)⟩⟩
        obtain ⟨-, found⟩ := found (by omega)
        onward $(listing "_item") _ _ (by exact is.2.2.1)
        rintro value after ⟨rfl, -, there⟩
        straight []
        exact .inr ⟨_, found, there high⟩
      theorem $(named "_get") (depth : Nat) {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : $type) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $get_key) [.object map, $held key] state (Right fun value after => after = state ∧ (value = .nothing ∨ Holds keys values key value)) :=
        ($(named "_got") depth key state is).then fun outcome after given => by
          cases outcome <;> first | exact given.elim | trivial | exact ⟨given.1, given.2.imp_left (·.1)⟩)
/-- Whether a key is there. -/
syntax "map_has " ident ident str str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(map_has $name $_ $key $value) => do
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    let (k, v) := (key.getString, value.getString)
    let (type, held, _, _) ← keyRules k
    let keying (part : String) := mkIdent (.mkSimple (k ++ part))
    let kind := Syntax.mkStrLit s!"map<{k}, {v}>"
    let has_key := Syntax.mkStrLit s!"has (map<{k}, {v}>, {k}) -> bool"
    `(theorem $(named "_has") (depth : Nat) {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : $type) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $has_key) [.object map, $held key] state (Right fun value after => after = state ∧ ∃ b, value = .truth b ∧ (b = true ↔ key ∈ keys)) := by
        refine Calls.right (function := function% $has_key) (by known) (by known) (by rfl) fun depth _ => ?_
        straight []
        onward $(named "_place") _ _ _ is
        rintro _ after ⟨rfl, at_, rfl, found, absent⟩
        straight [↓(above _ _).calls]
        refine ⟨fun high => List.mem_of_getElem? (found (by omega)).2, fun among => ?_⟩
        by_cases nowhere : at_ = 0
        · exact absurd among (absent nowhere)
        · exact (found nowhere).1)
map_words terms term_list "int" "Term"
map_words truths bool_list "int" "bool"
map_words places places_list "int" "list<int>"
map_words keeps kept_list "int" "list<Kept>"
map_words ids int_list "text" "int"
map_taken terms term_list "int" "Term"
map_has terms term_list "int" "Term"
map_has truths bool_list "int" "bool"
map_get places places_list "int" "list<int>"
map_get keeps kept_list "int" "list<Kept>"
map_has ids int_list "text" "int"
rests_on ids_set
rests_on ids_has
rests_on keeps_get
rests_on terms_set
rests_on keeps_set
rests_on terms_taken
rests_on truths_has
end Language.Kernel
