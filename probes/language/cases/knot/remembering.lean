/- What the checker keeps of the terms it met: a pair kept was good when it was put in, and is good when it is found. -/
import memories
import same
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ### Objects that change, hidden from what is said of the others -/

theorem hide_more {own : Nat → Bool} {objects more : List Object} (old : ∀ address, own address = true → address < objects.length) : hide own (objects ++ more) = hide own objects ++ more := by
  apply List.ext_getElem?
  intro address
  simp only [hide, List.getElem?_mapIdx]
  by_cases inside : address < objects.length
  · simp [List.getElem?_append_left, inside]
  · have : own address = false := by cases is : own address <;> first | rfl | exact absurd (old _ is) inside
    simp [List.getElem?_append_right, Nat.le_of_not_lt inside, this]
theorem hide_grows {own : Nat → Bool} {objects : List Object} (old : ∀ address, own address = true → address < objects.length) (more : List Object) : Sees (hide own objects) (hide own (objects ++ more)) := by
  rw [hide_more old]; exact Sees.more _
theorem hide_same {own : Nat → Bool} {state after : State} {places : List Nat} (h : Elsewhere state after places) (among : ∀ address ∈ places, own address = true) : hide own after.objects = hide own state.objects := by
  apply List.ext_getElem?
  intro address
  simp only [hide, List.getElem?_mapIdx]
  by_cases is : own address = true
  · have : after.objects[address]?.isSome = state.objects[address]?.isSome := by
      rcases Nat.lt_or_ge address state.objects.length with low | high
      · rw [List.getElem?_eq_getElem low, List.getElem?_eq_getElem (h.count ▸ low)]; rfl
      · rw [List.getElem?_eq_none high, List.getElem?_eq_none (h.count ▸ high)]
    revert this; cases after.objects[address]? <;> cases state.objects[address]? <;> simp [is]
  · rw [h.same address fun at_ => is (among _ at_)]
theorem hide_sees {own : Nat → Bool} {objects : List Object} : Sees (hide own objects) objects := State.hiding_sees (state := ⟨[], [], objects, {}⟩)

/-! ### Pairs kept -/

/-- Among these objects the value of wax keeps this result of this term. -/
def Keeps (objects : List Object) (of result : Term) (value : Value) : Prop := ∃ address x y, value = .object address ∧ objects[address]? = some (.record "Kept" [("of", x), ("result", y)]) ∧ Held objects of x ∧ Held objects result y
theorem Keeps.seen {objects others : List Object} {of result : Term} {value : Value} (sees : Sees objects others) (h : Keeps objects of result value) : Keeps others of result value := by
  obtain ⟨address, x, y, rfl, there, hx, hy⟩ := h
  exact ⟨address, x, y, rfl, sees there (by nofun), hx.seen sees, hy.seen sees⟩
/-- Every item keeps a good result. -/
def AllKept (objects : List Object) (good : Term → Term → Prop) (value : Value) : Prop := ∃ address items, value = .object address ∧ objects[address]? = some (.list items) ∧ ∀ item ∈ items, ∃ of result, Keeps objects of result item ∧ good of result
theorem AllKept.seen {objects others : List Object} {good : Term → Term → Prop} {value : Value} (sees : Sees objects others) (h : AllKept objects good value) : AllKept others good value := by
  obtain ⟨address, items, rfl, there, each⟩ := h
  exact ⟨address, items, rfl, sees there (by nofun), fun item is => let ⟨of, result, keeps, well⟩ := each item is; ⟨of, result, keeps.seen sees, well⟩⟩
/-- A memory of the checker whose pairs are all good; its map's lists are among the objects that change. -/
structure Remembers (own : Nat → Bool) (objects : List Object) (good : Term → Term → Prop) (memory : Nat) (map : Nat) (places : Nat × Nat × Nat) : Prop where
  there : (hide own objects)[memory]? = some (.record "Memory" [("kept", .object map)])
  mapped : ∃ keys values, MapOf "map<int, list<Kept>>" objects keys values map places ∧ ∀ value ∈ values, AllKept (hide own objects) good value
  own_keys : own places.1 = true
  own_values : own places.2.1 = true
  own_slots : own places.2.2 = true

theorem kept_missing (is : value = .nothing ∧ b = true ∨ (∃ address, value = .object address) ∧ b = false) : Gives exported (key% "missing (list<Kept>?) -> bool") [value] (.truth b) := by
  rcases is with ⟨rfl, rfl⟩ | ⟨⟨address, rfl⟩, rfl⟩ <;> word_does []
theorem kept_failed (value : Value) : Gives exported (key% "failed (list<Kept>) -> bool") [value] (.truth false) := by word_does []
theorem present_nothing : Gives exported (key% "present (list<Kept>?) -> bool") [.nothing] (.truth false) := by word_does [↓(kept_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls]
theorem present_object (address : Nat) : Gives exported (key% "present (list<Kept>?) -> bool") [.object address] (.truth true) := by
  word_does [↓(kept_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls, ↓(kept_failed _).calls]

/-- A field of a record. -/
theorem part_is {objects : List Object} {address : Nat} {word : String} {fields : List (String × Value)} (there : objects[address]? = some (.record word fields)) (now : State) (field : String) (still : now.objects = objects) :
    now.part field (.object address) = fields.lookup field := by subst still; simp [State.part, there, Object.fields]
/-- Reading a variable asks nothing of the objects. -/
theorem read_made {key other : String} {value : Value} {locals globals : List (String × Value)} {objects : List Object} {world : Host.World} :
    (State.mk (replaced key value locals) globals objects world).read other = if other = key then some value else (State.mk locals globals objects world).read other := read_write (state := State.mk locals globals objects world)
theorem write_made {key : String} {value : Value} {state : State} : (state.write key value).locals = replaced key value state.locals := by cases state; rfl
theorem walked_kept (value : Value) : Gives exported (key% "walked (list<Kept>) -> list<Kept>") [value] value := by word_does []
/-- The kernel's comparison of two terms, both seen with the changing objects hidden. -/
theorem same_apart {own : Nat → Bool} {one other : Term} {x y : Value} (state : State) (hx : Held (hide own state.objects) one x) (hy : Held (hide own state.objects) other y) (old : ∀ address, own address = true → address < state.objects.length) :
    Calls exported (key% "same (Term, Term) -> bool") [x, y] state (Right fun value after => ∃ yes more, value = .truth yes ∧ after = { state with objects := state.objects ++ more } ∧ (yes = true → one = other)) := by
  refine (Calls.among (same_is one other x y (state.hiding own) hx hy) (fun _ h => h) old).then ?_
  rintro _ _ ⟨value, more, rfl, rfl, yes, rfl, is, -⟩
  exact ⟨yes, more, rfl, rfl, is⟩

/-- What `remembered` gives: nothing, or a good result, new objects beside the old. -/
def Remembered (own : Nat → Bool) (good : Term → Term → Prop) (of : Term) (state : State) (value : Value) (after : State) : Prop :=
  ∃ more, after = { state with objects := state.objects ++ more } ∧ (value = .nothing ∨ ∃ result, Held (hide own after.objects) result value ∧ good of result)
theorem remembered_is (depth : Nat) {own : Nat → Bool} {good : Term → Term → Prop} {memory map : Nat} {places : Nat × Nat × Nat} {of : Term} {x : Value} (state : State)
    (is : Remembers own state.objects good memory map places) (old : ∀ address, own address = true → address < state.objects.length) (hx : Held (hide own state.objects) of x) :
    Calls (checking depth) (key% "remembered (Memory, Term) -> Term?") [.object memory, x] state (Right (Remembered own good of state)) := by
  obtain ⟨at_memory, ⟨keys, values, mapped, all⟩, -, -, -⟩ := is
  obtain ⟨hash, parts⟩ := (hx.seen hide_sees).parts
  have at_memory := hide_sees at_memory (by nofun)
  have hash_is := fun locals => (parts (State.mk locals state.globals state.objects state.world) rfl).1
  refine Calls.right (function := function% "remembered (Memory, Term) -> Term?") (by known) (by known) (by rfl) fun depth _ => ?_
  have memory_is := part_is at_memory
  straight [memory_is, hash_is, List.lookup]
  onward keeps_get _ _ _ mapped
  rintro found after ⟨rfl, found_is⟩
  straight []
  have rest : (found = .nothing ∧ ∃ extra list items, found = .nothing ∧ extra = [Object.list items] ∧ items = ([] : List Value) ∧ list = state.objects.length) ∨
      ∃ list items, found = .object list ∧ (hide own state.objects)[list]? = some (.list items) ∧ ∀ item ∈ items, ∃ of result, Keeps (hide own state.objects) of result item ∧ good of result := by
    rcases found_is with is | ⟨_, -, is⟩
    · exact .inl ⟨is, _, _, _, is, rfl, rfl, rfl⟩
    · obtain ⟨list, items, rfl, listed, each⟩ := all _ (List.mem_of_getElem? is)
      exact .inr ⟨list, items, rfl, listed, each⟩
  rcases rest with ⟨-, extra, list, items, rfl, extra_is, items_is, list_is⟩ | ⟨list, items, rfl, listed, each⟩
  · straight [↓present_nothing.calls, ↓(walked_kept _).calls]
    refine (pair_list_count _ (by simp; rfl) _).mpr ?_
    refine ⟨_, rfl, Meets.times (fun _ now => now = { state with locals := now.locals, objects := state.objects ++ [Object.list []] }) 0 rfl (fun _ _ low => absurd low (by omega)) rfl ?_⟩
    rintro now is
    turning []
    exact ⟨[.list []], by rw [is], .inl rfl⟩
  · straight [↓(present_object _).calls, ↓(walked_kept _).calls]
    have listed := hide_sees listed (by nofun)
    refine (pair_list_count _ (by exact listed) _).mpr ?_
    refine ⟨_, rfl, Meets.times (fun _ now => now.read (variable% "held·" 1 ∈ "remembered (Memory, Term) -> Term?") = some (.object list) ∧ now.read (variable% "of" ∈ "remembered (Memory, Term) -> Term?") = some x ∧
      now.globals = state.globals ∧ now.world = state.world ∧ ∃ more, now.objects = state.objects ++ more) items.length rfl ?_ ⟨by reads, by reads, rfl, rfl, [], by simp [State.counting, State.write]⟩ ?_⟩
    · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, of_is, rfl, rfl, more, rfl⟩
      turning [held_is, of_is]
      onward pair_list_item _ _ (by exact kept _ listed)
      rintro item after ⟨rfl, among, -⟩
      obtain ⟨other, result, keeps, well⟩ := each _ among
      have sees : Sees (hide own state.objects) (hide own (state.objects ++ more)) := hide_grows old _
      obtain ⟨pair, y, z, rfl, pair_there, hy, hz⟩ := keeps.seen sees
      have pair_is := part_is (hide_sees pair_there (by nofun))
      turning [held_is, of_is, pair_is, List.lookup]
      have alike := fun locals => same_apart (State.mk locals state.globals (state.objects ++ more) state.world) hy (hx.seen sees) fun address is => by have := old _ is; simp; omega
      onward alike _
      rintro _ after ⟨yes, others, rfl, rfl, is⟩
      have pair_is := part_is (kept others (hide_sees pair_there (by nofun)))
      turning [read_made, write_made, pair_is, List.lookup]
      refine ⟨fun yes => ⟨more ++ others, by simp, .inr ⟨result, ?_, is yes ▸ well⟩⟩, fun _ => ⟨⟨held_is, of_is, more ++ others, by simp⟩, rfl⟩⟩
      exact hz.seen (hide_grows (fun address is => by have := old _ is; simp; omega) others)
    · rintro ⟨locals, _, _, _⟩ ⟨-, -, rfl, rfl, more, rfl⟩
      turning []
      exact ⟨more, rfl, .inl rfl⟩
rests_on remembered_is
end Language.Kernel
