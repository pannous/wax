/- What the checker puts into its memory of terms. -/
import joining
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- New objects may stand beside the old, and of those only the ones at these places may have changed. -/
structure Grown (state after : State) (places : List Nat) : Prop where
  locals : after.locals = state.locals
  globals : after.globals = state.globals
  world : after.world = state.world
  long : state.objects.length ≤ after.objects.length
  same : ∀ address, address < state.objects.length → address ∉ places → after.objects[address]? = state.objects[address]?
theorem Elsewhere.grown {state after : State} {places : List Nat} (h : Elsewhere state after places) : Grown state after places := ⟨h.locals, h.globals, h.world, h.count ▸ Nat.le_refl _, fun address _ => h.same address⟩
theorem Grown.more {state : State} (places : List Nat) (more : List Object) : Grown state { state with objects := state.objects ++ more } places :=
  ⟨rfl, rfl, rfl, by simp, fun _ low _ => List.getElem?_append_left low⟩
theorem Grown.then {one two three : State} {places : List Nat} (first : Grown one two places) (next : Grown two three places) : Grown one three places :=
  ⟨next.locals.trans first.locals, next.globals.trans first.globals, next.world.trans first.world, Nat.le_trans first.long next.long,
    fun address low is => (next.same address (Nat.lt_of_lt_of_le low first.long) is).trans (first.same address low is)⟩
theorem Grown.wider {state after : State} {places others : List Nat} (h : Grown state after places) (among : ∀ address ∈ places, address ∈ others) : Grown state after others := { h with same := fun address low is => h.same address low fun at_ => is (among _ at_) }
/-- What is said of the objects that do not change is still so. -/
theorem Grown.sees {own : Nat → Bool} {state after : State} {places : List Nat} (h : Grown state after places) (among : ∀ address ∈ places, own address = true) : Sees (hide own state.objects) (hide own after.objects) := by
  intro address object there seen
  simp only [hide, List.getElem?_mapIdx, Option.map_eq_some_iff] at there ⊢
  obtain ⟨found, there, is⟩ := there
  refine ⟨found, ?_, is⟩
  rw [h.same address (List.getElem?_eq_some_iff.mp there).1, there]
  intro at_; simp [among _ at_] at is; exact seen is.symm
theorem MapOf.more {kind : String} {objects : List Object} {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (h : MapOf kind objects keys values map places) (more : List Object) : MapOf kind (objects ++ more) keys values map places := by
  obtain ⟨a, b, c, ⟨slots, all, d⟩, rest⟩ := h
  exact ⟨kept _ a, kept _ b, kept _ c, ⟨slots, all, kept _ d⟩, rest⟩
/-- The values of a map entered are those before and the new one. -/
theorem Entered.each {keys keys' : List Int} {values values' : List Value} {key : Int} {value : Value} (h : Entered keys values key value keys' values') (one : keys'.length = values'.length) {v : Value} (is : v ∈ values') : v ∈ values ∨ v = value := by
  obtain ⟨place, inside, rfl⟩ := List.getElem_of_mem is
  rcases h place _ _ (List.getElem?_eq_getElem (one ▸ inside)) (List.getElem?_eq_getElem inside) with ⟨-, old⟩ | ⟨-, new⟩
  · exact .inl (List.mem_of_getElem? old)
  · exact .inr new
abbrev among (places : Nat × Nat × Nat) : List Nat := [places.1, places.2.1, places.2.2]
theorem Remembers.owned {own : Nat → Bool} {objects : List Object} {good : Term → Term → Prop} {memory map : Nat} {places : Nat × Nat × Nat} (is : Remembers own objects good memory map places) : ∀ address ∈ among places, own address = true := by
  have := is.own_keys; have := is.own_values; have := is.own_slots
  intro address at_; simp at at_; rcases at_ with rfl | rfl | rfl <;> assumption

theorem Held.hashed {objects : List Object} {term : Term} {value : Value} (h : Held objects term value) : ∃ hash, ∀ (more : List Object) (state : State), state.objects = objects ++ more → state.part "hash" value = some (.int hash) := by
  obtain ⟨_, _, hash, rfl, there, _⟩ := Held.is.mp h
  exact ⟨hash, fun more state same => by simp [State.part, same, kept more there, Term.object, Object.fields, List.lookup]⟩
theorem kept_made (of result : Value) (state : State) (post : Post) : Calls exported (key% "Kept (Term, Term) -> Kept") [of, result] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Kept" [("of", of), ("result", result)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  body_does

/-- `remember` keeps a good result; it changes the memory's own lists alone. -/
theorem remember_is (depth : Nat) {own : Nat → Bool} {good : Term → Term → Prop} {memory map : Nat} {places : Nat × Nat × Nat} {of result : Term} {x y : Value} (state : State)
    (is : Remembers own state.objects good memory map places) (old : ∀ address, own address = true → address < state.objects.length) (hx : Held (hide own state.objects) of x) (hy : Held (hide own state.objects) result y) (well : good of result) :
    Calls (checking depth) (key% "remember (Memory, Term, Term) -> ø") [.object memory, x, y] state (Right fun _ after => Grown state after (among places) ∧ Remembers own after.objects good memory map places) := by
  have owned := is.owned
  obtain ⟨at_memory, ⟨keys, values, mapped, all⟩, own_keys, own_values, own_slots⟩ := is
  obtain ⟨hash, hashed⟩ := (hx.seen hide_sees).hashed
  have hash_is := fun (now : State) (still : now.objects = state.objects) => hashed [] now (by simpa using still)
  have memory_is := part_is (hide_sees at_memory (by nofun))
  refine Calls.right (function := function% "remember (Memory, Term, Term) -> ø") (by rfl) (by rfl) (by rfl) fun depth _ => ?_
  straight [memory_is, hash_is, List.lookup]
  onward keeps_get _ _ _ mapped
  rintro found after ⟨rfl, found_is⟩
  straight []
  have joins {a b at_ : Nat} {items : List Value} {objects : List Object} (more : List Object) (grown : objects = state.objects ++ more) (locals : List (String × Value))
      (ha : objects[a]? = some (.list items)) (all : ∀ item ∈ items, ∃ of result, Keeps (hide own state.objects) of result item ∧ good of result)
      (hb : objects[b]? = some (.list [.object at_])) (pair : objects[at_]? = some (.record "Kept" [("of", x), ("result", y)])) (new_ : state.objects.length ≤ at_) :
      Calls exported (key% "+ (list<Kept>, list<Kept>) -> list<Kept>") [.object a, .object b] (State.mk locals state.globals objects state.world) (Right fun value after => ∃ more,
        after = State.mk locals state.globals (state.objects ++ more) state.world ∧ AllKept (hide own (state.objects ++ more)) good value) := by
    refine (pair_list_joined (State.mk locals state.globals objects state.world) ha hb).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
    obtain ⟨extra, list, rfl, rfl, far, there⟩ := given
    have far : objects.length ≤ list := far
    have long : state.objects.length ≤ objects.length := by simp [grown]
    have sees : Sees (hide own state.objects) (hide own (state.objects ++ (more ++ extra))) := hide_grows old _
    have unhidden (address : Nat) (high : state.objects.length ≤ address) : own address = false := by cases is : own address <;> first | rfl | exact absurd (old _ is) (by omega)
    refine ⟨more ++ extra, by simp [grown], list, items.take COPIED ++ [.object at_], rfl, ?_, ?_⟩
    · have : (state.objects ++ (more ++ extra))[list]? = some (.list (items.take COPIED ++ [.object at_])) := by rw [← List.append_assoc, ← grown]; exact there
      simp [hide, this, unhidden list (by omega)]
    · intro item is
      rcases List.mem_append.mp is with old | new
      · obtain ⟨of, result, keeps, well⟩ := all _ (List.mem_of_mem_take old)
        exact ⟨of, result, keeps.seen sees, well⟩
      · obtain rfl := List.mem_singleton.mp new
        refine ⟨of, result, ⟨at_, x, y, rfl, ?_, hx.seen sees, hy.seen sees⟩, well⟩
        have := kept extra pair
        rw [grown, List.append_assoc] at this
        simp [hide, this, unhidden at_ new_]
  have sets (more : List Object) (locals : List (String × Value)) {value : Value} (well : AllKept (hide own (state.objects ++ more)) good value) :
      Calls (checking depth) (key% "set (list<Kept>, map<int, list<Kept>>, int) -> ø") [value, .object map, .int hash] (State.mk locals state.globals (state.objects ++ more) state.world)
        (Right fun _ after => Grown state { after with locals := state.locals } (among places) ∧ Remembers own after.objects good memory map places) := by
    refine (keeps_set depth value hash _ (mapped.more more)).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨elsewhere, keys', values', mapped', entered⟩ := given
    have sees : Sees (hide own (state.objects ++ more)) (hide own after.objects) := elsewhere.grown.sees owned
    have first : Sees (hide own state.objects) (hide own (state.objects ++ more)) := hide_grows old more
    refine ⟨⟨rfl, elsewhere.globals, elsewhere.world, Nat.le_trans (Grown.more (state := state) [] more).long elsewhere.grown.long, fun address low apart => ?_⟩, sees (first at_memory (by nofun)) (by nofun), ⟨keys', values', mapped', fun v is => ?_⟩, own_keys, own_values, own_slots⟩
    · exact (elsewhere.same address apart).trans (List.getElem?_append_left low)
    · rcases entered.each mapped'.2.2.2.2.2.2.2 is with old | rfl
      · exact ((all _ old).seen first).seen sees
      · exact well.seen sees
  rcases found_is with rfl | ⟨_, -, found_is⟩
  · straight [↓present_nothing.calls]
    refine (kept_made _ _ _ _).mpr ?_
    straight []
    onward joins (at_ := state.objects.length + 1) _ (by simp only [List.append_assoc]; rfl) _ (items := []) (by simp) (by simp) (by rw [List.getElem?_append_right (by simp)]; simp) (by simp) (by simp)
    rintro value after ⟨more, rfl, well⟩
    have memory_is := part_is (kept more (hide_sees at_memory (by nofun)))
    straight [memory_is, hashed more, List.lookup]
    onward sets more _ well
    rintro _ after is
    straight []
    exact is
  · obtain ⟨list, items, rfl, listed, each⟩ := all _ (List.mem_of_getElem? found_is)
    straight [↓(present_object _).calls]
    refine (kept_made _ _ _ _).mpr ?_
    straight []
    onward joins (at_ := state.objects.length) _ (by simp only [List.append_assoc]; rfl) _ (items := items) (kept _ (kept _ (hide_sees listed (by nofun)))) each (by simp) (by simp) (by simp)
    rintro value after ⟨more, rfl, well⟩
    have memory_is := part_is (kept more (hide_sees at_memory (by nofun)))
    straight [memory_is, hashed more, List.lookup]
    onward sets more _ well
    rintro _ after is
    straight []
    exact is
rests_on remember_is
end Language.Kernel
