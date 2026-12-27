/- An item taken out of a list, and a key with its value out of a map. -/
import memories
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- So many items after this place moved down one. -/
def Moved (items : List Value) (at_ done : Nat) (more : List Value) : Prop :=
  more.length = items.length ∧ ∀ i : Nat, more[i]? = if at_ ≤ i ∧ i < at_ + done then items[i + 1]? else items[i]?
theorem Moved.none {items : List Value} {at_ : Nat} : Moved items at_ 0 items := ⟨rfl, fun i => by rw [if_neg (by omega)]⟩
theorem Moved.next {items more : List Value} {at_ done : Nat} (h : Moved items at_ done more) (within : at_ + done + 1 < items.length) {value : Value} (is : more[at_ + done + 1]? = some value) :
    Moved items at_ (done + 1) (more.set (at_ + done) value) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  rw [h.2, if_neg (by omega)] at is
  by_cases same : at_ + done = i
  · subst same
    rw [List.getElem?_set_self (by have := h.1; omega), if_pos (by omega), is]
  · rw [List.getElem?_set_ne same, h.2]
    by_cases before : at_ ≤ i ∧ i < at_ + done
    · rw [if_pos before, if_pos (by omega)]
    · rw [if_neg before, if_neg (by omega)]
theorem Moved.last {items more : List Value} {at_ : Nat} (within : at_ < items.length) (h : Moved items at_ (items.length - 1 - at_) more) : more.dropLast = items.eraseIdx at_ := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_eraseIdx, List.getElem?_dropLast, h.1, h.2]
  by_cases inside : i < items.length - 1
  · rw [if_pos inside]
    by_cases before : i < at_
    · rw [if_pos before, if_neg (by omega)]
    · rw [if_neg before, if_pos (by omega)]
  · rw [if_neg inside]
    split
    · omega
    · rw [List.getElem?_eq_none (by omega)]

/-- An item taken out at its place, counted from 0. -/
syntax "list_removes " ident str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(list_removes $name $item) => do
    let of := item.getString
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    let pop := Syntax.mkStrLit s!"pop (list<{of}>) -> {of}"
    let count := Syntax.mkStrLit s!"# (list<{of}>) -> int"
    let remove := Syntax.mkStrLit s!"remove_at (list<{of}>, int) -> {of}"
    `(theorem $(named "_popped") {address : Nat} {items : List Value} (state : State) (there : state.objects[address]? = some (.list items)) :
          Calls exported (key% $pop) [.object address] state (Right fun _ after => after = state.listed address items.dropLast) := by
        refine Calls.of_does (function := _) (by known) (by rfl) ?_
        straight [pop_operates there]
        cases items.getLast? <;> simp [noneLeft, called, Right, State.listed]
      theorem $(named "_removed") {address : Nat} {items : List Value} (at_ : Nat) (within : at_ < items.length) (state : State) (there : state.objects[address]? = some (.list items)) :
          Calls exported (key% $remove) [.object address, .int at_] state (Right fun _ after => after = state.listed address (items.eraseIdx at_)) := by
        have inside : address < state.objects.length := (List.getElem?_eq_some_iff.mp there).1
        have counts : ∀ now more post, now.objects = state.objects.set address (.list more) → (Calls exported (key% $count) [.object address] now post ↔ post (.value (.int more.length)) now) :=
          fun now more post same => $(named "_count") now (by rw [same]; simp [inside]) post
        have counts_first := fun locals post => $(named "_count") (State.mk locals state.globals state.objects state.world) there post
        refine Calls.plainly (function := _) (by known) (by rfl) ?_
        straight [↓(below _ _).calls, ↓(at_least _ _).calls, ↓counts_first, ↓(position at_ (by omega)).calls]
        refine ⟨fun no => absurd no (by omega), fun no => absurd no (by omega), fun _ => ?_⟩
        onward $(named "_item") _ _ (by exact there)
        rintro found after ⟨rfl, -, -⟩
        straight [↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts_first]
        refine Meets.each (fun done now => (∃ more, Moved items at_ done more ∧ now.objects = state.objects.set address (.list more)) ∧ now.read (variable% "xs" ∈ $remove) = some (.object address) ∧ now.read (variable% "first·" ∈ $remove) = some (.int ((at_ : Int) + 1)) ∧
          now.read (variable% "removed" ∈ $remove) = some found ∧ now.globals = state.globals ∧ now.world = state.world) (items.length - 1 - at_) (by omega) ?_ ⟨⟨items, .none, (set_there there).symm⟩, by reads, by reads, by reads, rfl, rfl⟩ ?_
        · rintro done ⟨locals, _, _, _⟩ within' ⟨⟨more, moved, rfl⟩, xs_is, first_is, removed_is, rfl, rfl⟩
          have there' : (state.objects.set address (.list more))[address]? = some (.list more) := by simp [inside]
          turning [xs_is, first_is, ↓(subtracted _ _).calls, ↓(added _ _).calls]
          have there := there'
          rw [show (at_ : Int) + 1 + ((done : Int) + 1) - 1 = ((at_ + done + 1 : Nat) : Int) by omega]
          refine ((position _ (by omega)).calls _ _).mpr ?_
          turning [xs_is]
          onward $(named "_item") _ _ (by exact there')
          rintro value after ⟨rfl, -, item⟩
          have item := item (by omega)
          rw [show ((at_ : Int) + done + 1 + 1 - 1).toNat = at_ + done + 1 by omega] at item
          turning [xs_is, ↓(subtracted _ _).calls]
          refine ((position _ (by omega)).calls _ _).mpr ?_
          turning [xs_is]
          onward $(named "_set") _ _ _ (by exact there')
          rintro _ after ⟨place, where_, rfl⟩
          obtain rfl : place = at_ + done := (where_ (by omega)).trans (by omega)
          turning []
          exact ⟨⟨⟨_, moved.next (by omega) item, by simp [State.listed, write_objects]⟩, by reads [read_listed, xs_is], by reads [read_listed, first_is], by reads [read_listed, removed_is], rfl, rfl⟩, by reads [read_listed], by reads [read_listed]⟩
        · rintro ⟨locals, _, _, _⟩ ⟨⟨more, moved, rfl⟩, xs_is, first_is, removed_is, rfl, rfl⟩
          have there' : (state.objects.set address (.list more))[address]? = some (.list more) := by simp [inside]
          turning [xs_is]
          onward $(named "_popped") _ (by exact there')
          rintro _ after rfl
          turning [read_listed, removed_is]
          simp [State.listed, moved.last within])
list_removes int_list "int"
list_removes bool_list "bool"

/-- A key and its value taken out: neither the key nor a value of it is left, and what is left was there. -/
syntax "map_removes " ident ident str str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(map_removes $name $list $key $value) => do
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    let listing (part : String) := mkIdentFrom list (list.getId.appendAfter part)
    let (k, v) := (key.getString, value.getString)
    let (type, held, _, _) ← keyRules k
    let keying (part : String) := mkIdent (.mkSimple (k ++ part))
    let kind := Syntax.mkStrLit s!"map<{k}, {v}>"
    let values_key := Syntax.mkStrLit s!"held_values (map<{k}, {v}>) -> list<{v}>"
    let remove_key := Syntax.mkStrLit s!"remove (map<{k}, {v}>, {k}) -> ø"
    `(theorem $(named "_removed") (depth : Nat) {keys : List $type} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : $type) (state : State) (is : MapOf $kind state.objects keys values map places) :
          Calls (checking depth) (key% $remove_key) [.object map, $held key] state (Right fun _ after => Elsewhere state after [places.1, places.2.1, places.2.2] ∧ ∃ keys', (∃ values', MapOf $kind after.objects keys' values' map places) ∧ key ∉ keys' ∧
            ∀ other ∈ keys', other ∈ keys) := by
        obtain ⟨map_there, keys_there, values_there, ⟨slots, all, slots_there⟩, one, two, three, length⟩ := id is
        refine Calls.right (function := function% $remove_key) (by known) (by known) (by rfl) fun depth _ => ?_
        have keys_is := fun locals post => $(named "_held_keys") (State.mk locals state.globals state.objects state.world) is post
        straight []
        onward $(named "_place") _ _ _ is
        rintro _ after ⟨rfl, at_, rfl, found, absent⟩
        straight [↓(above _ _).calls]
        refine ⟨fun high => ?_, fun low => ?_⟩
        · obtain ⟨n, rfl⟩ : ∃ n : Nat, at_ = n + 1 := ⟨(at_ - 1).toNat, by omega⟩
          have found : keys[n]? = some key := by simpa using (found (by omega)).2
          have within : n < keys.length := (List.getElem?_eq_some_iff.mp found).1
          have cut {α β : Type} (f : α → β) (items : List α) : (items.map f).eraseIdx n = (items.eraseIdx n).map f := by
            apply List.ext_getElem?; intro i; simp only [List.getElem?_eraseIdx, List.getElem?_map]; split <;> rfl
          have values_is : ∀ now post, now.objects[map]? = state.objects[map]? → (Calls exported (key% $values_key) [.object map] now post ↔ post (.value (.object places.2.1)) now) := fun now post same =>
            Calls.gives (Calls.of_does (function := _) (by known) (by rfl) (by body_does [State.part, Object.fields, same, map_there])) post
          obtain ⟨a, b, c⟩ := MapHeld.apart is
          have inside := (List.getElem?_eq_some_iff.mp keys_there).1
          have inside' := (List.getElem?_eq_some_iff.mp values_there).1
          straight [↓keys_is, ↓(subtracted _ _).calls]
          onward $(keying "_list_removed") (items := keys.map $held) n (by simpa using within) _ (by exact keys_there)
          rintro _ after rfl
          straight [State.listed]
          refine (values_is _ _ (by simp [a.symm])).mpr ?_
          straight [↓(subtracted _ _).calls]
          onward $(listing "_removed") (items := values) n (by omega) _ (by simp only []; rw [List.getElem?_set_ne one]; exact values_there)
          rintro _ after rfl
          straight [State.listed]
          rw [cut]
          have after_ : MapHeld $kind ((state.objects.set places.1 (.list ((keys.eraseIdx n).map $held))).set places.2.1 (.list (values.eraseIdx n))) (keys.eraseIdx n) (values.eraseIdx n) map places fun slots => AllPlaces slots ∧ (false = true → 0 < (keys.eraseIdx n).length ∧ (slots = [] ∨ Reaches (keys.eraseIdx n) slots ((keys.eraseIdx n).length - 1))) :=
            ⟨by simp [a.symm, b.symm, map_there], by simp [one.symm, inside]; exact fun _ _ => rfl, by simp [inside'], ⟨slots, ⟨all.1, nofun⟩, by simp [two, three, slots_there]⟩, one, two, three, by simp [List.length_eraseIdx, length]⟩
          onward $(named "_reslotted") _ false _ (by exact after_)
          rintro _ after ⟨more, all', ways, rfl⟩
          straight [State.listed]
          have single := all.2.2
          refine ⟨⟨rfl, rfl, rfl, by simp, fun other apart => ?_⟩, _, ⟨_, after_.slotted ⟨all', ways, single.sublist (List.eraseIdx_sublist _ _)⟩⟩, ?_, fun other among => List.mem_of_mem_eraseIdx among⟩
          · simp at apart
            simp [Ne.symm apart.1, Ne.symm apart.2.1, Ne.symm apart.2.2]
          · intro among
            obtain ⟨place, at_place, is_key⟩ := List.mem_eraseIdx_iff_getElem?.mp among
            exact at_place ((List.Nodup.getElem?_inj (by exact (List.getElem?_eq_some_iff.mp is_key).1) single).mp (is_key.trans found.symm))
        · by_cases nowhere : at_ = 0
          · exact ⟨.none, _, ⟨_, is⟩, absent nowhere, fun _ among => among⟩
          · exact absurd (found nowhere).1 (by omega))
map_removes truths bool_list "int" "bool"
rests_on truths_removed
end Language.Kernel
